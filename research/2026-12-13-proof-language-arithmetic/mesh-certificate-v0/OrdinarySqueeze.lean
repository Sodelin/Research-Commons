import OrdinaryTag
set_option autoImplicit false
namespace OrdinarySqueeze
open FreeSeam OrdinaryTag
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

private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h

private theorem tl (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

open AdjacentSplice (delta Same)
open RelationalTail (Sep)

private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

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

private theorem joinNear {v w : Value} (e : ¬Sep (2*k) x y) (f : ¬Sep (2*k) v w) :
    ¬Sep k (add x v) (add y w) := by
  intro h
  rcases RelationalTail.split h (add y v) with z|z
  · exact e ((shiftSep _ _ _ _).mp z)
  rw [sym y v,sym y w] at z
  exact f ((shiftSep _ _ _ _).mp z)




open RelationalTail (lower_cutoff)
variable {v w : Value} {G : Graph} {n : Nat}

private theorem scaleLe (xy : le x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*u.d) ≤ delta y x * (u.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q

def Found (G : Graph) (a c v : Value) := ∃ t, le a t ∧ le t c ∧ G t v

-- Pick two actual ordinates on the window, not a supremum or an infimum.
theorem extremes {g : Grid i x y} (e : Read G a c g v) :
    ∃ l u, Found G a c l ∧ Found G a c u ∧ le (area x y l) v ∧ le v (area x y u) := by
  induction e with
  | @leaf x y t _ _ h =>
    obtain ⟨w,p,q,r,_⟩ := h
    exact ⟨t,t,⟨w,p,q,r⟩,⟨w,p,q,r⟩,refl _,refl _⟩
  | @join x m y p q g h _ _ left right =>
    obtain ⟨a,b,f,t,lo,hi⟩ := left
    obtain ⟨c,d,r,s,l,u⟩ := right
    obtain ⟨z,za,zc,w⟩ := BoundedSeam.smaller a c
    obtain ⟨v,bv,dv,i⟩ : ∃ v, le b v ∧ le d v ∧ (v=b ∨ v=d) := by
      by_cases e : b.v*d.d<d.v*b.d
      · exact ⟨d,weak e,refl _,.inr rfl⟩
      exact ⟨b,refl _,order e,.inl rfl⟩
    refine ⟨z,v,w.elim (fun e => e.symm ▸ f) (fun e => e.symm ▸ r),
      i.elim (fun e => e.symm ▸ t) (fun e => e.symm ▸ s),?_,?_⟩
    · exact trans (asle (show Same _ _ from (telescope x m y z).symm))
        (both (trans (scaleLe (ordered g) za) lo) (trans (scaleLe (ordered h) zc) l))
    exact trans (both (trans hi (scaleLe (ordered g) bv)) (trans u (scaleLe (ordered h) dv)))
      (asle (telescope x m y v))

-- Fix the coarser ordinary mesh k first. Every sufficiently fine near-tag
-- sum can be squeezed between genuine k-readings, to any strict tolerance.
def Squeeze (G : Graph) (a c : Value) (k : Int) :=
  ∀ j : Int, 0<j → ∃ n, ∀ v, Late (base G a c) n v →
    ∃ l u, OrdinaryTag.Sum G k a c l ∧ OrdinaryTag.Sum G k a c u ∧ ¬Sep j v l ∧ ¬Sep j u v

theorem cell (G : Graph) (ac : lt a c) (f : ¬Sep k a c) : Squeeze G a c k := by
  intro j hj
  refine ⟨0,?_⟩
  rintro v ⟨_,_,_,e⟩
  obtain ⟨l,u,⟨x,h,g,b⟩,⟨y,t,s,q⟩,p,r⟩ := extremes e
  exact ⟨_,_,.leaf ac f h g b,.leaf ac f t s q,
    fun bad => noLt p (RelationalTail.pos hj bad),fun bad => noLt r (RelationalTail.pos hj bad)⟩

theorem seam (ab : lt a b) (bc : lt b c) (d : Dense G a c) (e : Box G a c l u)
    (p : Squeeze G a b k) (q : Squeeze G b c k) : Squeeze G a c k := by
  intro j hj
  have f := mulPos (positive 1) hj
  have h := mulPos (positive 1) f
  obtain ⟨n,r⟩ := p _ h
  obtain ⟨m,t⟩ := q _ h
  have dl : Dense G a b := FreeReflection.interior d (refl _) ab (weak bc) (fun _ _ _ _ g => g)
  have dr : Dense G b c := FreeReflection.interior d (weak ab) bc (refl _) (fun _ _ _ _ g => g)
  have g : Local (glue b G G) a b c l u 1 := by
    rintro x v ax xc (⟨_,z⟩|⟨_,z⟩) _
    · exact e x v ax xc z
    exact e x v ax xc z
  obtain ⟨i,z⟩ := FreeAddition.approximate ab bc dl dr g (positive 0) f (n+m)
  refine ⟨i,?_⟩
  rintro v ⟨s,is',w⟩
  have w' : Block (glue b G G) a c (stage s) a c v := by
    apply keep w
    intro x y ax xc h _ _ _ _
    by_cases bx : b.v*x.d<x.v*b.d
    · exact ⟨ax,xc,.inr ⟨weak bx,h⟩⟩
    exact ⟨ax,xc,.inl ⟨order bx,h⟩⟩
  obtain ⟨_,⟨_,hi,x,y,hx,hy,rfl⟩,g',h'⟩ := z v ⟨s,is',w'⟩
  obtain ⟨_,_,a₁,b₁,c₁,d₁⟩ := r x (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) hi) hx)
  obtain ⟨_,_,a₂,b₂,c₂,d₂⟩ := t y (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) hi) hy)
  exact ⟨_,_,.join a₁ a₂,.join b₁ b₂,
    fun bad => (RelationalTail.split bad (add x y)).elim g' (joinNear c₁ c₂),
    fun bad => (RelationalTail.split bad (add x y)).elim (joinNear d₁ d₂) h'⟩

theorem squeeze (d : Dense G a c) (e : Box G a c l u) (r : OrdinaryTag.Sum G k a c v) :
    Squeeze G a c k := by
  induction r with
  | leaf ac f _ _ _ => exact cell G ac f
  | @join a b c x y p q left right =>
    have ab := positive_span p
    have bc := positive_span q
    exact seam ab bc d e
      (left (FreeReflection.interior d (refl _) ab (weak bc) (fun _ _ _ _ g => g))
        (fun t v at' tb => e t v at' (trans tb (weak bc))))
      (right (FreeReflection.interior d (weak ab) bc (refl _) (fun _ _ _ _ g => g))
        (fun t v bt tc => e t v (trans (weak ab) bt) tc))

#print axioms extremes
#print axioms cell
#print axioms seam
#print axioms squeeze

open CutShape (IsCut)

theorem promote (s : Supply (ordinary G a c)) : Supply (base G a c) :=
  fun n => let ⟨v,r⟩ := s n; ⟨v,include_late r⟩

theorem supplied (ac : lt a c) (s : Supply (base G a c)) : Supply (ordinary G a c) :=
  OrdinaryTag.supply.mpr ⟨ac,(MixedCriterion.support s).2⟩

theorem near_cauchy (s : Supply (ordinary G a c)) (c' : Cauchy (ordinary G a c)) :
    Cauchy (base G a c) := by
  obtain ⟨ac,d⟩ := OrdinaryTag.supply.mp s
  obtain ⟨l,u,e⟩ := bounded s c'
  intro j hj
  have h := mulPos (positive 1) hj
  have g := mulPos (positive 1) h
  obtain ⟨n,r⟩ := c' _ g
  obtain ⟨_,v⟩ := make ac d (stage n)
  obtain ⟨p,f⟩ := squeeze d e v _ h
  obtain ⟨q,t⟩ := squeeze d e v _ g
  refine ⟨p+q,?_⟩
  intro x y i o bad
  obtain ⟨a',_,l',_,yl,_⟩ := f y (lower_cutoff (Nat.le_add_right _ _) o)
  obtain ⟨_,c',_,u',_,ux⟩ := t x (lower_cutoff (Nat.le_add_left _ _) i)
  exact r c' a' ⟨n,Nat.le_refl _,u'⟩ ⟨n,Nat.le_refl _,l'⟩
    ((RelationalTail.split ((RelationalTail.split bad a').resolve_left yl) c').resolve_right ux)

-- Strict tests agree on every bounded dense graph, not just convergent
-- ones. The graph need not be single-valued at any of its points.
theorem tests (ac : lt a c) (d : Dense G a c) (e : Box G a c l u) (p : Value) :
    (Lower (ordinary G a c) p ↔ Lower (base G a c) p) ∧
    (Upper (ordinary G a c) p ↔ Upper (base G a c) p) := by
  constructor
  · constructor
    · rintro ⟨k,hk,n,t⟩
      obtain ⟨_,v⟩ := make ac d (stage n)
      have h := mulPos (positive 1) hk
      obtain ⟨m,q⟩ := squeeze d e v _ h
      refine ⟨_,h,m,?_⟩
      intro x f
      obtain ⟨y,_,g,_,o,_⟩ := q x f
      exact (RelationalTail.split (t y ⟨n,Nat.le_refl _,g⟩) x).resolve_right o
    rintro ⟨k,hk,n,t⟩
    exact ⟨k,hk,n,fun x f => t x (include_late f)⟩
  constructor
  · rintro ⟨k,hk,n,t⟩
    obtain ⟨_,v⟩ := make ac d (stage n)
    have h := mulPos (positive 1) hk
    obtain ⟨m,q⟩ := squeeze d e v _ h
    refine ⟨_,h,m,?_⟩
    intro x f
    obtain ⟨_,y,_,g,_,o⟩ := q x f
    exact (RelationalTail.split (t y ⟨n,Nat.le_refl _,g⟩) x).resolve_left o
  rintro ⟨k,hk,n,t⟩
  exact ⟨k,hk,n,fun x f => t x (include_late f)⟩

theorem criterion (ac : lt a c) :
    (Supply (ordinary G a c) ∧ IsCut (ordinary G a c)) ↔
    (Supply (base G a c) ∧ IsCut (base G a c)) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨promote s,CleanCut.cut (promote s) (near_cauchy s (MixedCriterion.law h))⟩
  rintro ⟨s,h⟩
  have t := supplied ac s
  refine ⟨t,CleanCut.cut t ?_⟩
  intro j hj
  obtain ⟨n,r⟩ := MixedCriterion.law h j hj
  exact ⟨n,fun x y e f => r x y (include_late e) (include_late f)⟩

theorem agreement (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c)) (p : Value) :
    (Lower (ordinary G a c) p ↔ Lower (base G a c) p) ∧
    (Upper (ordinary G a c) p ↔ Upper (base G a c) p) := by
  obtain ⟨ac,d⟩ := OrdinaryTag.supply.mp s
  obtain ⟨_,_,e⟩ := bounded s (MixedCriterion.law h)
  exact tests ac d e p

#print axioms promote
#print axioms supplied
#print axioms near_cauchy
#print axioms tests
#print axioms criterion
#print axioms agreement
end OrdinarySqueeze
