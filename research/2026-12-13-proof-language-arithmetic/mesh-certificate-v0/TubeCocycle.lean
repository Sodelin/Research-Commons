import TubeCalculus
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

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}
private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _


private theorem cancel (x y : Value) : Same (add (add x y) (neg x)) y := by
  have e (a b : Int) : a+b+ -a=b := by rw [comm a,asc,inverse,Int.add_zero]
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [distributeLeft _ _ x.d, slide x.v,timesComm y.d x.d,timesComm (-x.v),timesNeg,
    timesComm (x.d*y.d) x.v,e,slide y.v,slide y.v,slide x.d,slide x.d,timesComm y.d x.d]


-- Use the identical middle reading to obtain one cofinal certificate.
-- No requirement that other readings coordinate their sampling stages.
theorem telescope (x y z : Value) :
    Same (add (add y (neg x)) (add z (neg y))) (add z (neg x)) := by
  rw [sym y (neg x),assoc,←assoc y z,sym z (neg x)]
  exact carryAdd rfl (cancel y z)

theorem joint (x : Supply U) (y : Supply V) (z : Supply W)
    (n : Nat) : ∃ p q, Late (pair (difference V U) (difference W V)) n p ∧
      Late (difference W U) n q ∧ Same p q := by
  obtain ⟨u,f⟩ := x n
  obtain ⟨v,g⟩ := y n
  obtain ⟨w,h⟩ := z n
  exact ⟨_,_,assemble (PrimitiveIncrement.late.mpr ⟨_,_,g,f,rfl⟩)
    (PrimitiveIncrement.late.mpr ⟨_,_,h,g,rfl⟩),
    PrimitiveIncrement.late.mpr ⟨_,_,h,f,rfl⟩,telescope u v w⟩

theorem compose (x : Ready U) (y : Ready V) (z : Ready W) :
    Agree (pair (difference V U) (difference W V)) (difference W U) ∧
    PlusCuts (difference V U) (difference W V) (difference W U) := by
  have s := PiecewiseMesh.supply.mpr ⟨PrimitiveIncrement.supply y.1 x.1,
    PrimitiveIncrement.supply z.1 y.1⟩
  have c := PiecewiseMesh.close (PrimitiveIncrement.below y.2 x.2) (PrimitiveIncrement.below z.2 y.2)
  have t := PrimitiveIncrement.supply z.1 x.1
  have d := PrimitiveIncrement.below z.2 x.2
  have h := (RelationalTail.same_iff s t c d).mpr (JoinAudit.exact_enough s t c d (joint x.1 y.1 z.1))
  refine ⟨h,?_⟩
  intro p
  obtain ⟨l,r⟩ := FixedSorted.both s t h p
  obtain ⟨i,j⟩ := PiecewiseMesh.addition s c p
  exact ⟨l.symm.trans i,r.symm.trans j⟩

theorem cocycle (w : Ready (solid H a b (rat a) (rat b)))
    (x : Inside a b X) (y : Inside a b Y) (z : Inside a b Z) :
    Agree (pair (oriented H a b X Y) (oriented H a b Y Z)) (oriented H a b X Z) ∧
    PlusCuts (oriented H a b X Y) (oriented H a b Y Z) (oriented H a b X Z) :=
  compose (paths w x) (paths w y) (paths w z)

#print axioms telescope
#print axioms joint
#print axioms compose
#print axioms cocycle
end TubeSlope
