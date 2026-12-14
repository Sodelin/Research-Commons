import TubeSlope
set_option autoImplicit false
namespace TubeSlope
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
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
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

variable {S : Family}

theorem weaken (t : Solid H a b j X Y S) (hk : 0<k) (kj : k≤j) :
    Solid H a b k X Y S := by
  induction t with
  | leaf o f g h =>
    obtain ⟨p,q,x,y,b⟩ := f
    exact .leaf o ⟨p,q,x,y,fun bad => b (tri bad
      (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) kj))⟩ g h
  | join _ _ s t => exact .join s t

private theorem refineTube (hk : 0<k) (kj : k≤j) (t : Tube j S v) : Tube k S v :=
  let ⟨n,f⟩ := t
  ⟨n,fun _ g => RationalProgram.clip hk kj (f _ g)⟩

-- Any pair of late readings at independently chosen fine scales is
-- literally a late whole reading, with factor two for the two error tubes.
theorem include_pair (H : NameGraph) (a b : Value) (X Y Z : Point) (n : Nat) :
    ∃ m, n≤m ∧ ∀ z, Late (pair (solid H a b X Y) (solid H a b Y Z)) m z →
      Late (solid H a b X Z) n z := by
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

theorem exact (l : Supply (solid H a b X Y)) (r : Supply (solid H a b Y Z)) :
    MovingSeam.Exact (solid H a b X Y) (solid H a b Y Z) (solid H a b X Z) := by
  intro n
  obtain ⟨m,p,f⟩ := include_pair H a b X Y Z n
  obtain ⟨x,h⟩ := l m
  obtain ⟨y,g⟩ := r m
  exact ⟨x,y,lower_cutoff p h,lower_cutoff p g,f _ (assemble h g)⟩

theorem reflect (l : Supply (solid H a b X Y)) (r : Supply (solid H a b Y Z))
    (w : Cauchy (solid H a b X Z)) :
    Cauchy (solid H a b X Y) ∧ Cauchy (solid H a b Y Z) := by
  apply PiecewiseMesh.separate (PiecewiseMesh.supply.mpr ⟨l,r⟩)
  intro k hk
  obtain ⟨n,p⟩ := w k hk
  obtain ⟨m,_,f⟩ := include_pair H a b X Y Z n
  exact ⟨m,fun x y h g => p x y (f x h) (f y g)⟩

theorem addition (l : Supply (solid H a b X Y)) (r : Supply (solid H a b Y Z))
    (w : Cauchy (solid H a b X Z)) :
    IsCut (solid H a b X Y) ∧ IsCut (solid H a b Y Z) ∧
      MovingSeam.PlusCuts (solid H a b X Y) (solid H a b Y Z) (solid H a b X Z) := by
  obtain ⟨p,q⟩ := reflect l r w
  exact ⟨CleanCut.cut l p,CleanCut.cut r q,(PureSeam.exact_cuts (exact l r) p q w).2.2.2⟩



def secant (H : NameGraph) (a b : Value) (Z X Y : Point) :=
  formed (guess X) (solid H a b Z X) (guess Y) (solid H a b Z Y)

theorem transport (i : Ready (solid H a b X Y)) (l : Ready (solid H a b Z X))
    (r : Ready (solid H a b Z Y)) (p : Value) :
    (Lower (rate H a b X Y) p ↔ Lower (secant H a b Z X Y) p) ∧
    (Upper (rate H a b X Y) p ↔ Upper (secant H a b Z X Y) p) := by
  obtain ⟨_,j,_,_,t,_⟩ := i.1 0
  have z := GridReadout.ordered (TubeFTC.realize t (positive j))
  exact FixedSorted.both (ready i).1 (WindowRate.formed_ready l r z).1
    (agree i l r (exact l.1 i.1)) p

#print axioms weaken
#print axioms include_pair
#print axioms exact
#print axioms reflect
#print axioms addition
#print axioms transport
end TubeSlope
