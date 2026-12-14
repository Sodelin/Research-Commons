import MixedMesh
set_option autoImplicit false
namespace MixedCriterion
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open RelationalTail (Sep)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

-- Rational order arithmetic from IntrinsicGauge.
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]


private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem cofinal (k : Int) : ∃ n, k≤stage n := by
  by_cases h : 0<k
  · obtain ⟨n,e⟩ := oneRep h
    exact ⟨n,e.symm ▸ refl _⟩
  exact ⟨0,tri (order h) (weak (positive 0))⟩


variable {G : Graph} {F : Step a c}

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

theorem at_point {g : Grid k x y} (e : Read G a c g z) (xp : le x p) (py : le p y) :
    ∃ v w, le a v ∧ le v c ∧ G v w ∧ Near k p v := by
  induction e with
  | @leaf x y v _ _ h =>
    obtain ⟨t,m,n,r,q⟩ := h
    exact ⟨t,v,m,n,r,q p xp py⟩
  | @join x y z _ _ _ _ _ _ left right =>
    by_cases h : p.v*y.d<y.v*p.d
    · exact left xp (weak h)
    exact right (order h) py

theorem support (s : Supply (base G a c)) : le a c ∧ Dense G a c := by
  constructor
  · obtain ⟨_,_,_,g,_⟩ := s 0
    exact ordered g
  intro t p q at' tc pt tq
  obtain ⟨m,e⟩ := cofinal (p.d*t.d)
  obtain ⟨n,f⟩ := cofinal (t.d*q.d)
  obtain ⟨_,i,hi,g,h⟩ := s (m+n)
  obtain ⟨v,w,av,vc,gw,lo,up⟩ := at_point h at' tc
  have a' := promote (mulPos p.pos t.pos)
    (tri e (stageLe (Nat.le_trans (Nat.le_add_right _ _) hi))) (gapSep pt)
  have b' := promote (mulPos t.pos q.pos)
    (tri f (stageLe (Nat.le_trans (Nat.le_add_left _ _) hi))) (gapSep tq)
  refine ⟨v,w,av,vc,?_,?_,gw⟩
  · by_cases pv : p.v*v.d<v.v*p.d
    · exact pv
    exact False.elim (up (CutMesh.left (positive i) (order pv) a'))
  by_cases vq : v.v*q.d<q.v*v.d
  · exact vq
  exact False.elim (lo (CutMesh.right (positive i) (order vq) b'))

theorem supplied : Supply (mixed G F) ↔ le a c ∧ Dense G a c := by
  constructor
  · intro s
    apply support
    intro n
    obtain ⟨_,i,h,g,x,_,e,_⟩ := s n
    exact ⟨x,i,h,g,e⟩
  rintro ⟨ac,d⟩ n
  obtain ⟨_,_,_,_,h⟩ := shared ac d F n
  exact ⟨_,h⟩

theorem cancel (h : Cauchy (mixed G F)) : Cauchy (base G a c) := by
  intro j hj
  obtain ⟨m,p⟩ := h _ (mulPos (positive 1) hj)
  obtain ⟨n,q⟩ := joint F _ (mulPos (positive 1) hj)
  refine ⟨m+n,?_⟩
  rintro x y ⟨i,hi,g,r⟩ ⟨k,hk,t,s⟩ bad
  obtain ⟨u,a'⟩ := StepMesh.supplied g F
  obtain ⟨v,b'⟩ := StepMesh.supplied t F
  have left := p (add x u) (add y v)
    ⟨i,Nat.le_trans (Nat.le_add_right _ _) hi,g,x,u,r,a',rfl⟩
    ⟨k,Nat.le_trans (Nat.le_add_right _ _) hk,t,y,v,s,b',rfl⟩
  have right := q v u ⟨k,Nat.le_trans (Nat.le_add_left _ _) hk,t,b'⟩
    ⟨i,Nat.le_trans (Nat.le_add_left _ _) hi,g,a'⟩
  have d := (RelationalTail.split ((shiftSep y x v j).mpr bad) (add x u)).resolve_left left
  rw [sym x u,sym x v] at d
  exact right ((shiftSep _ _ _ _).mp d)

theorem criterion : (Supply (mixed G F) ∧ Cauchy (mixed G F)) ↔
    (Supply (base G a c) ∧ Cauchy (base G a c)) := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨ac,d⟩ := supplied.mp s
    refine ⟨?_,cancel h⟩
    intro n
    obtain ⟨x,_,e,_⟩ := shared ac d F n
    exact ⟨x,e⟩
  rintro ⟨s,h⟩
  exact ⟨supplied.mpr (support s),combine h F⟩

#print axioms at_point
#print axioms support
#print axioms supplied
#print axioms cancel
#print axioms criterion


open CutShape (IsCut)
open RelationalTail (lower_cutoff)

-- Locatedness and separation force small tails, not a selector.
theorem law {R : Family} (c : IsCut R) : Cauchy R := by
  have d : Core (Lower R) (Upper R) := ⟨fun p l u => noLt (refl _) (c.separated p p l u),
    fun x y h => c.located x y h,c.rounded_lower,c.rounded_upper⟩
  obtain ⟨l,g⟩ := c.inhabited_lower
  obtain ⟨u,h⟩ := c.inhabited_upper
  intro k hk
  obtain ⟨p,q,⟨_,i,n,f⟩,⟨_,j,m,t⟩,s⟩ := CutMesh.narrow d g h hk
  refine ⟨n+m,?_⟩
  intro x y hx hy bad
  have py := RelationalTail.pos i (f y (lower_cutoff (Nat.le_add_right _ _) hy))
  have xq := RelationalTail.pos j (t x (lower_cutoff (Nat.le_add_left _ _) hx))
  exact s (CutMesh.left hk (weak py) (CutMesh.right hk (weak xq) bad))

theorem cuts : (Supply (mixed G F) ∧ IsCut (mixed G F)) ↔
    (Supply (base G a c) ∧ IsCut (base G a c)) := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨u,v⟩ := criterion.mp (And.intro s (law h))
    exact ⟨u,CleanCut.cut u v⟩
  rintro ⟨s,h⟩
  obtain ⟨u,v⟩ := (criterion (F:=F)).mpr (And.intro s (law h))
  exact ⟨u,CleanCut.cut u v⟩

theorem exact_cuts (s : Supply (mixed G F)) (h : IsCut (mixed G F)) :
    IsCut (base G a c) ∧ ∀ p,
      (Lower (mixed G F) p ↔ ∃ q r, Lower (base G a c) q ∧ lt r (total F) ∧ lt p (add q r)) ∧
      (Upper (mixed G F) p ↔ ∃ q r, Upper (base G a c) q ∧ lt (total F) r ∧ lt (add q r) p) := by
  obtain ⟨ac,d⟩ := supplied.mp s
  have w := law h
  have b := cancel w
  obtain ⟨l,r,_,g⟩ := PureSeam.exact_cuts (shared ac d F) b (joint F) w
  refine ⟨CleanCut.cut l b,?_⟩
  intro p
  constructor
  · apply ((g p).1).trans
    constructor
    · rintro ⟨q,z,f,j,k⟩
      exact ⟨q,z,f,(jumpValue r z).1.mp j,k⟩
    rintro ⟨q,z,f,j,k⟩
    exact ⟨q,z,f,(jumpValue r z).1.mpr j,k⟩
  apply ((g p).2).trans
  constructor
  · rintro ⟨q,z,f,j,k⟩
    exact ⟨q,z,f,(jumpValue r z).2.mp j,k⟩
  rintro ⟨q,z,f,j,k⟩
  exact ⟨q,z,f,(jumpValue r z).2.mpr j,k⟩


#print axioms law
#print axioms cuts
#print axioms exact_cuts
end MixedCriterion
