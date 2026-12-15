import SparseQuotientDirected1840
import ChartFreePrimitiveUniqueness1830
set_option autoImplicit false
namespace HybridPrimitiveBridge
open ModulusZone (Value)
open CutHost (Point)
open ClosureTag (Inside)
open CutAudit (lt)
open WindowSlope (le)
open RationalDensity (Graph Dense)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open RationalCancellationTransfer (image)
open NormalizedSeamQuotients (Unaligned)

/-- Shared dense observations compare a normalized quotient tree with
    any independently controlled secant primitive, regardless of how the
    two proofs generate their approximants. -/
theorem agree {a b : Value} {P Q d : Value → Value} {S : Value → Value → Value}
    {M C : Int} {G H : Graph} (T : Unaligned P G a b)
    (U : SecantProduct.Control Q S d a b M C)
    (D : Dense H a b) (m : ∀ t w, le a t → le t b → H t w → G t w)
    (K : ∀ t w, H t w → AdjacentSplice.Same w (d t))
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    Agree (difference (image P a b Y) (image P a b X))
      (difference (image Q a b Y) (image Q a b X)) := by
  obtain ⟨g,e⟩ := NormalizedSeamQuotients.exact T
  have ab := (OrdinaryTag.supply.mp g.1).1
  have ep := SparseQuotientDirected.exact_thin m e
  obtain ⟨h,eq⟩ := ChartFreeSecantFTC.primitive_on U ab K D
  exact ChartFreePrimitiveUniqueness.same_increment h ab ep eq x y

#print axioms agree
end HybridPrimitiveBridge
