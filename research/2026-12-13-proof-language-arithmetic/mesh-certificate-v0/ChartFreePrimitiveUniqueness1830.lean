import ChartFreeDirectedFTC1825
set_option autoImplicit false
namespace ChartFreePrimitiveUniqueness
open ModulusZone (Value)
open CutHost (Point)
open CutAudit (lt)
open RationalDensity (Graph)
open ClosureTag (Inside)
open NamedGraph (Agree)
open RelationalTail (Supply)
open RationalCancellationTransfer (image RationalExact)
open PrimitiveIncrement (difference)
open IntrinsicDirectedAnchor (intrinsic)
open OrdinaryFreeSeam (Integrates)
open CompletedPacket (increment)
open ChartFreeDirectedFTC (marginal_ready order_free)

variable {a b : Value} {G : Graph} {P Q : Value → Value} {X Y : Point}

/-- One integrable observation graph cannot distinguish two certified
    primitives' directed differences, at any represented endpoints. -/
theorem same_increment (g : Integrates G a b) (ab : lt a b)
    (p : RationalExact G a b (increment P)) (q : RationalExact G a b (increment Q))
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (difference (image P a b Y) (image P a b X))
      (difference (image Q a b Y) (image Q a b X)) := by
  have h := order_free g ab p x y
  have k := order_free g ab q x y
  have s := (IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left a)
    (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left a) (MovingWindow.atom 0)) g x y).1
  exact NamedGraph.trans s ⟨h.2,h.1⟩ k

/-- A common dense compatible graph suffices. The two candidate
    derivatives are not assumed equal away from observed legal tags. -/
theorem controlled_pair {dp dq : Value → Value} {Sp Sq : Value → Value → Value}
    {Mp Cp Mq Cq : Int} (p : SecantProduct.Control P Sp dp a b Mp Cp)
    (q : SecantProduct.Control Q Sq dq a b Mq Cq) (ab : lt a b)
    (hp : ∀ t v, G t v → AdjacentSplice.Same v (dp t))
    (hq : ∀ t v, G t v → AdjacentSplice.Same v (dq t))
    (d : RationalDensity.Dense G a b) (x : Inside a b X) (y : Inside a b Y) :
    Agree (difference (image P a b Y) (image P a b X))
      (difference (image Q a b Y) (image Q a b X)) := by
  obtain ⟨g,E⟩ := ChartFreeSecantFTC.primitive_on p ab hp d
  obtain ⟨_,F⟩ := ChartFreeSecantFTC.primitive_on q ab hq d
  exact same_increment g ab E F x y

#print axioms same_increment
#print axioms controlled_pair
end ChartFreePrimitiveUniqueness
