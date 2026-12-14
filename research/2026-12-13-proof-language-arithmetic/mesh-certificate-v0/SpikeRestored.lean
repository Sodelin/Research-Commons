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

namespace Gap

theorem local_zero (k : Int) (T : Point) :
    LimitAt (sample k) (atom 0) (atom 1) T (rat (atom 0)) := by
  intro j hj
  obtain ⟨p,l⟩ := T.left
  obtain ⟨q,r⟩ := T.right
  refine ⟨p,q,l,r,?_⟩
  intro _ W _ _ _ g n
  have u : le (atom 0) (unit hj) := by
    dsimp only [le,atom,unit]
    rw [zeroTimes,Int.one_mul]
    exact weak (positive 0)
  exact ⟨_,_,RealGrid.fixed (atom 0) n,pointread g.2 n,rightward _ u,rightward _ u⟩

def filled := extensionSum (sample 0) (sample 1) (atom 0) (atom 1)

theorem restored :
    (¬ Supply (ordinary (superpose (sample 0) (sample 1)) left right)) ∧
    Ready (ordinary filled left right) ∧
    ∀ X Y, Inside (atom 0) (atom 1) X → Inside (atom 0) (atom 1) Y →
      Ready (signed filled (atom 0) (atom 1) X Y) ∧
      PlusCuts (signed (sample 0) (atom 0) (atom 1) X Y)
        (signed (sample 1) (atom 0) (atom 1) X Y)
        (signed filled (atom 0) (atom 1) X Y) :=
  ⟨obstruction.2.2,repaired obstruction.1 obstruction.2.1
    (one_sided obstruction.1.1 (fun T _ _ _ => ⟨_,local_zero 1 T⟩))⟩

#print axioms local_zero
#print axioms restored
end Gap
end Spike.Stack
