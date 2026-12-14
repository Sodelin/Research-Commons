import TubeCompleted
set_option autoImplicit false
namespace TubeFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

open RealGrid (Partition)
open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
variable {S : Family}

-- Weaken both geometric resolution and the tag graph. The same
-- represented sum tree remains available; no retagging is required.
theorem weaken (q : Partition (graph H j) a b j X Y S) (hk : 0<k) (kj : k≤j) :
    Partition (graph H k) a b k X Y S := by
  have p := RealJoin.weaken q hk kj
  clear q
  induction p with
  | leaf o f t d =>
    refine .leaf o f t ?_
    intro l u r w i x y z
    obtain ⟨a,v,e,c,u,p,q,y,z⟩ := d _ _ _ _ i x y z
    exact ⟨a,v,e,c,clip hk kj u,p,q,y,z⟩
  | join _ _ l r => exact .join l r

private theorem refineTube (hk : 0<k) (kj : k≤j) (t : Tube j S v) : Tube k S v :=
  let ⟨n,f⟩ := t
  ⟨n,fun _ g => RationalProgram.clip hk kj (f _ g)⟩

-- Any pair of late readings at independently chosen fine scales is
-- literally a late whole reading, with factor two for the two error tubes.
theorem include_pair (H : NameGraph) (a b : Value) (X Y Z : Point) (n : Nat) :
    ∃ m, n≤m ∧ ∀ z, Late (pair (readings H a b X Y) (readings H a b Y Z)) m z →
      Late (readings H a b X Z) n z := by
  obtain ⟨d,w⟩ := oneRep (show 0<2*stage n from mulPos (positive 1) (positive n))
  have g : 2*stage n ≤ stage d := w.symm ▸ refl _
  refine ⟨n+d,Nat.le_add_right _ _,?_⟩
  rintro z ⟨m,p,v,w,⟨i,mi,S,s,f⟩,⟨j,mj,U,t,h⟩,rfl⟩
  have e := stageLe (Nat.le_trans (Nat.le_add_right _ _) p)
  have a' := tri g (stageLe (Nat.le_trans (Nat.le_add_left _ _) p))
  have k := mulPos (positive 1) (positive n)
  exact ⟨n,Nat.le_refl _,pair S U,.join
    (weaken s (positive n) (tri e (stageLe mi))) (weaken t (positive n) (tri e (stageLe mj))),
    RealJoin.combine (refineTube k (tri a' (stageLe mi)) f) (refineTube k (tri a' (stageLe mj)) h)⟩

theorem exact (l : Supply (readings H a b X Y)) (r : Supply (readings H a b Y Z)) :
    Exact (readings H a b X Y) (readings H a b Y Z) (readings H a b X Z) := by
  intro n
  obtain ⟨m,p,f⟩ := include_pair H a b X Y Z n
  obtain ⟨x,h⟩ := l m
  obtain ⟨y,g⟩ := r m
  exact ⟨x,y,lower_cutoff p h,lower_cutoff p g,f _ (assemble h g)⟩

theorem reflect (l : Supply (readings H a b X Y)) (r : Supply (readings H a b Y Z))
    (w : Cauchy (readings H a b X Z)) :
    Cauchy (readings H a b X Y) ∧ Cauchy (readings H a b Y Z) := by
  apply PiecewiseMesh.separate (PiecewiseMesh.supply.mpr ⟨l,r⟩)
  intro k hk
  obtain ⟨n,p⟩ := w k hk
  obtain ⟨m,_,f⟩ := include_pair H a b X Y Z n
  exact ⟨m,fun x y h g => p x y (f x h) (f y g)⟩

theorem addition (l : Supply (readings H a b X Y)) (r : Supply (readings H a b Y Z))
    (w : Cauchy (readings H a b X Z)) :
    IsCut (readings H a b X Y) ∧ IsCut (readings H a b Y Z) ∧
      PlusCuts (readings H a b X Y) (readings H a b Y Z) (readings H a b X Z) := by
  obtain ⟨p,q⟩ := reflect l r w
  exact ⟨CleanCut.cut l p,CleanCut.cut r q,(PureSeam.exact_cuts (exact l r) p q w).2.2.2⟩


theorem seam (ab : lt a b) (s : Total P a b) (d : Domain H a b) (h : Secants P H a b)
    (l : Span a b X Y) (r : Span a b Y Z) :
    PlusCuts (readings H a b X Y) (readings H a b Y Z) (readings H a b X Z) := by
  have span : Span a b X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  exact (addition (supplied_real ab s d h l) (supplied_real ab s d h r)
    (MixedCriterion.law (completed ab s d h span).2.1)).2.2

#print axioms weaken
#print axioms include_pair
#print axioms exact
#print axioms reflect
#print axioms addition
#print axioms seam
end TubeFTC
