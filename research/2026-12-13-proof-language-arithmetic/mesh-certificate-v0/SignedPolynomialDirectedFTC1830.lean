import SignedHornerControl1830
set_option autoImplicit false
namespace SignedPolynomialDirectedFTC
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same)
open IntrinsicDirectedAnchor (intrinsic)
open RationalCancellationTransfer (image)
open PrimitiveIncrement (difference)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)

theorem sparse (cs : List Value) {a b : Value} (ab : lt a b) {G : Graph}
    (d : Dense G a b) (h : ∀ t v, G t v → Same v (secant t t cs))
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    Integrates G a b ∧ Agree (intrinsic G x y)
      (difference (image (fun t=>eval t cs) a b Y) (image (fun t=>eval t cs) a b X)) := by
  obtain ⟨M,C,T⟩ := SignedHornerControl.control a b cs
  exact ChartFreeDirectedFTC.controlled T ab h d x y

theorem full (cs : List Value) {a b : Value} (ab : lt a b)
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    let G := ChartFreeSecantFTC.derivative (fun t=>secant t t cs)
    Integrates G a b ∧ Agree (intrinsic G x y)
      (difference (image (fun t=>eval t cs) a b Y) (image (fun t=>eval t cs) a b X)) :=
  sparse cs ab (ChartFreeSecantFTC.dense _) (fun _ _ e=>e) x y

#print axioms sparse
#print axioms full
end SignedPolynomialDirectedFTC

