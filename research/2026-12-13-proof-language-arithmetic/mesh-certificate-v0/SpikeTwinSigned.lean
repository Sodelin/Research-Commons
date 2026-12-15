import SpikeTwinPath
import SpikeRepair
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


theorem exact_signed (f : Supply (ordinary F (rat a) (rat b)))
    (g : Supply (ordinary J (rat a) (rat b)))
    (x : Inside a b X) (y : Inside a b Y) :
    Exact (signed F a b X Y) (signed J a b X Y) (oriented F J a b X Y) :=
  difference_joint (first f g y) (first f g x)

theorem all_pairs (f : Ready (ordinary F (rat a) (rat b)))
    (g : Ready (ordinary J (rat a) (rat b))) (x : Inside a b X) (y : Inside a b Y) :
    Ready (oriented F J a b X Y) ∧
    PlusCuts (signed F a b X Y) (signed J a b X Y) (oriented F J a b X Y) := by
  have l := stable f g x
  have r := stable f g y
  have h : Ready (oriented F J a b X Y) :=
    ⟨PrimitiveIncrement.supply r.1 l.1,PrimitiveIncrement.below r.2 l.2⟩
  exact ⟨h,(PureSeam.exact_cuts (exact_signed f.1 g.1 x y)
    (Path.any_pair f x y).2 (Path.any_pair g x y).2 h.2).2.2.2⟩

theorem tests (p : PlusCuts L R U) (q : PlusCuts L R V) (z : Value) :
    (Lower U z ↔ Lower V z) ∧ (Upper U z ↔ Upper V z) :=
  ⟨(p z).1.trans (q z).1.symm,(p z).2.trans (q z).2.symm⟩

-- A positive span can be evaluated directly instead of forming signed
-- differences. Both strict tests agree even for unrelated representations.
theorem positive_span (f : Ready (ordinary F (rat a) (rat b)))
    (g : Ready (ordinary J (rat a) (rat b))) (e : Span a b X Y) (p : Value) :
    (Lower (oriented F J a b X Y) p ↔ Lower (read F J X Y) p) ∧
    (Upper (oriented F J a b X Y) p ↔ Upper (read F J X Y) p) := by
  obtain ⟨x,y⟩ := Path.endpoints e
  exact tests (all_pairs f g x y).2
    (switch_plus (linear (Path.restriction f e) (Path.restriction g e)).2
      (Path.agreement f e) (Path.agreement g e)) p

theorem synchronized (f : Ready (ordinary F (rat a) (rat b)))
    (g : Ready (ordinary J (rat a) (rat b)))
    (s : Supply (ordinary (superpose F J) (rat a) (rat b)))
    (x : Inside a b X) (y : Inside a b Y) (p : Value) :
    (Lower (oriented F J a b X Y) p ↔ Lower (signed (superpose F J) a b X Y) p) ∧
    (Upper (oriented F J a b X Y) p ↔ Upper (signed (superpose F J) a b X Y) p) :=
  tests (all_pairs f g x y).2
    (signed_linear (Path.window f.1) (joint_supply.mp s).2 f.2 g.2 x y).2.2.2.2 p

open Gap (sample left right)
theorem disjoint_run :
    (∀ k X Y S, ¬Mesh (superpose (sample 0) (sample 1)) k X Y S) ∧
    Ready (read (sample 0) (sample 1) left right) ∧
    PlusCuts (ordinary (sample 0) left right) (ordinary (sample 1) left right)
      (read (sample 0) (sample 1) left right) :=
  ⟨Gap.no_mesh,linear Gap.obstruction.1 Gap.obstruction.2.1⟩

#print axioms exact_signed
#print axioms all_pairs
#print axioms tests
#print axioms positive_span
#print axioms synchronized
#print axioms disjoint_run
end Twin
end Spike.Stack
