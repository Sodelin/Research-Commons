import ChartFreeDirectedFTC1825
import SignedSquareFTC1825
set_option autoImplicit false
namespace SignedSquareDirected
open SignedSquareFTC (L R P D G)
open ModulusZone (Value)
open CutHost (Point)
open ClosureTag (Inside)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open RationalCancellationTransfer (image)
open PrimitiveIncrement (difference)
open CompletedPacket (increment)
open OrdinaryFreeSeam (Integrates)

private theorem whole_span : lt L R := by change (-1:Int)<1; decide

theorem represented {X Y : Point} (x : Inside L R X) (y : Inside L R Y) :
    Agree (intrinsic G x y) (difference (image P L R Y) (image P L R X)) :=
  (ChartFreeDirectedFTC.controlled (SignedSquareFTC.control (refl _) (refl _))
    whole_span (fun _ _ H=>H) (ChartFreeSecantFTC.dense D) x y).2

theorem reversed_crossing :
    Agree (intrinsic G
      (ChartFreeDirectedFTC.inside_rat (show le L SignedSquareFTC.half from by change (-2:Int)≤1; decide)
        (show le SignedSquareFTC.half R from by change (1:Int)≤2; decide))
      (ChartFreeDirectedFTC.inside_rat (show le L L from refl _) (weak whole_span)))
    (NamedGraph.constant (increment P SignedSquareFTC.half L)) := by
  have E := ChartFreeSecantFTC.primitive (SignedSquareFTC.control (refl _) (refl _)) whole_span
  exact ChartFreeDirectedFTC.rational_directed E.1 whole_span E.2
    (show le L SignedSquareFTC.half from by change (-2:Int)≤1; decide)
    (show le SignedSquareFTC.half R from by change (1:Int)≤2; decide)
    (refl _) (weak whole_span)

#print axioms represented
#print axioms reversed_crossing
end SignedSquareDirected
