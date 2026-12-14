import RealWindow
set_option autoImplicit false
namespace RealJoin
open RealGrid (Partition complete realize)
open ClosureTag (Adheres Estimate)
open CutHost (Point rat less)
open PiecewiseMesh (pair assemble)
open RateGate (Ready)
open RelationalTail (Sep lower_cutoff)
open WidthCancel (scaled)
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

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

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



variable {X Y Z T V : Point} {S U : Family} {G : Graph} {v w : Value} {n : Nat}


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

private theorem joinNear {v w : Value} (e : ¬Sep (2*k) x y) (f : ¬Sep (2*k) v w) :
    ¬Sep k (add x v) (add y w) := by
  intro h
  rcases RelationalTail.split h (add y v) with z|z
  · exact e ((shiftSep _ _ _ _).mp z)
  rw [sym y v,sym y w] at z
  exact f ((shiftSep _ _ _ _).mp z)




open RealWindow (readings Span)
open GridReadout (Tube)
open CutShape (IsCut)

theorem weaken (t : Partition G a c k X Y S) (hi : 0<i) (ik : i≤k) :
    Partition G a c i X Y S := by
  induction t with
  | leaf o f g h =>
    obtain ⟨p,q,x,y,b⟩ := f
    exact .leaf o ⟨p,q,x,y,fun bad => b (promote hi ik bad)⟩ g h
  | join _ _ s t => exact .join s t

theorem combine (e : Tube (2*k) S v) (f : Tube (2*k) U w) : Tube k (pair S U) (add v w) := by
  obtain ⟨i,p⟩ := e
  obtain ⟨j,q⟩ := f
  refine ⟨i+j,?_⟩
  rintro _ ⟨m,b,x,y,h,g,rfl⟩
  have l := p x (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) b) h)
  have r := q y (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) b) g)
  exact ⟨joinNear l.1 r.1,joinNear l.2 r.2⟩

private theorem refineTube (hk : 0<k) (ki : k≤i) (t : Tube i S v) : Tube k S v := by
  obtain ⟨m,f⟩ := t
  exact ⟨m,fun x h => ⟨fun bad => (f x h).1 (promote hk ki bad),
    fun bad => (f x h).2 (promote hk ki bad)⟩⟩

-- Any pair of late readings at independently chosen fine scales is
-- literally a late whole reading, with factor two for the two error tubes.
theorem include_pair (G : Graph) (a c : Value) (X Y Z : Point) (n : Nat) :
    ∃ m, n≤m ∧ ∀ z, Late (pair (readings G a c X Y) (readings G a c Y Z)) m z →
      Late (readings G a c X Z) n z := by
  obtain ⟨d,g⟩ := cofinal (2*stage n)
  refine ⟨n+d,Nat.le_add_right _ _,?_⟩
  rintro z ⟨m,p,v,w,⟨i,mi,S,s,f⟩,⟨j,mj,U,t,h⟩,rfl⟩
  have e := stageLe (Nat.le_trans (Nat.le_add_right _ _) p)
  have a' := tri g (stageLe (Nat.le_trans (Nat.le_add_left _ _) p))
  have k := mulPos (positive 1) (positive n)
  exact ⟨n,Nat.le_refl _,pair S U,.join
    (weaken s (positive n) (tri e (stageLe mi))) (weaken t (positive n) (tri e (stageLe mj))),
    combine (refineTube k (tri a' (stageLe mi)) f) (refineTube k (tri a' (stageLe mj)) h)⟩

theorem exact (l : Supply (readings G a c X Y)) (r : Supply (readings G a c Y Z)) :
    Exact (readings G a c X Y) (readings G a c Y Z) (readings G a c X Z) := by
  intro n
  obtain ⟨m,p,f⟩ := include_pair G a c X Y Z n
  obtain ⟨x,h⟩ := l m
  obtain ⟨y,g⟩ := r m
  exact ⟨x,y,lower_cutoff p h,lower_cutoff p g,f _ (assemble h g)⟩

theorem reflect (l : Supply (readings G a c X Y)) (r : Supply (readings G a c Y Z))
    (w : Cauchy (readings G a c X Z)) :
    Cauchy (readings G a c X Y) ∧ Cauchy (readings G a c Y Z) := by
  apply PiecewiseMesh.separate (PiecewiseMesh.supply.mpr ⟨l,r⟩)
  intro k hk
  obtain ⟨n,p⟩ := w k hk
  obtain ⟨m,_,f⟩ := include_pair G a c X Y Z n
  exact ⟨m,fun x y h g => p x y (f x h) (f y g)⟩

theorem addition (l : Supply (readings G a c X Y)) (r : Supply (readings G a c Y Z))
    (w : Cauchy (readings G a c X Z)) :
    IsCut (readings G a c X Y) ∧ IsCut (readings G a c Y Z) ∧
      PlusCuts (readings G a c X Y) (readings G a c Y Z) (readings G a c X Z) := by
  obtain ⟨p,q⟩ := reflect l r w
  exact ⟨CleanCut.cut l p,CleanCut.cut r q,(PureSeam.exact_cuts (exact l r) p q w).2.2.2⟩

theorem ordinary (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c))
    (l : Span a c X Y) (r : Span a c Y Z) :
    PlusCuts (readings G a c X Y) (readings G a c Y Z) (readings G a c X Z) := by
  have b : Span a c X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  have d := (OrdinaryTag.supply.mp s).2
  exact (addition (RealWindow.supply d l) (RealWindow.supply d r)
    (MixedCriterion.law (RealWindow.restriction s h b).2)).2.2

#print axioms weaken
#print axioms combine
#print axioms include_pair
#print axioms exact
#print axioms reflect
#print axioms addition
#print axioms ordinary
end RealJoin
