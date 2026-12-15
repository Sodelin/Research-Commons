import ChartFreeDirectedFTC1825
import NormalizedSeamQuotients
import FiniteGuardReadout
set_option autoImplicit false
namespace SignedQuotientDirected
open ModulusZone (Value)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open PrimitiveIncrement (difference)
open RationalCancellationTransfer (image)
open NormalizedSeamQuotients (Unaligned)
open CutAudit (lt)
open WindowSlope (le)
open FiniteHornerModulus (eval)
open WindowOscillation (InWindow)
open QuotientPacket (val slope)
variable {a b : Value} {X Y : Point}

/-- The checked tree supplies interval strictness as well as integral existence.
    Corrections are already included in the stitched primitive. -/
theorem tree {P : Value → Value} {G : RationalDensity.Graph} (d : Unaligned P G a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Integrates G a b ∧ Agree (intrinsic G x y)
      (difference (image P a b Y) (image P a b X)) := by
  obtain ⟨g,e⟩ := NormalizedSeamQuotients.exact d
  exact ⟨g,ChartFreeDirectedFTC.order_free g (OrdinaryTag.supply.mp g.1).1 e x y⟩

/-- Either sign of separation compiles to a checked denominator tree;
    no scale or tree is requested from the caller. -/
theorem margin (cs ds : List Value) (ab : lt a b) {l u : Value}
    (h : (0<l.v ∧ (∀ t, InWindow t a b → le l (eval t ds))) ∨
         (0< -u.v ∧ (∀ t, InWindow t a b → le (eval t ds) u)))
    (x : Inside a b X) (y : Inside a b Y) :
    Integrates (slope cs ds) a b ∧ Agree (intrinsic (slope cs ds) x y)
      (difference (image (val cs ds) a b Y) (image (val cs ds) a b X)) := by
  obtain ⟨n,s,H⟩ := (QuotientPacket.guard_iff ds (SignedOrderCore.weak ab)).mp
    (FiniteGuardReadout.window (fun t=>eval t ds) h)
  exact tree (.source (.leaf cs ds (n:=n) s ab H)) x y

#print axioms tree
#print axioms margin
end SignedQuotientDirected
