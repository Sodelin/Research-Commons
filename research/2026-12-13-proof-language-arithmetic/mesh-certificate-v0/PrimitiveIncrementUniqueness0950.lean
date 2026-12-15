import EndpointMarginals0945
set_option autoImplicit false
namespace PrimitiveIncrementUniqueness0950
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open MovingWindow (Near)
open MixedMesh (stage)
open OrdinaryFreeSeam (Integrates)
open RationalCancellationTransfer (RationalExact)
variable {G : Graph} {a b x y : Value} {F H : Value → Value → Value}
variable {P Q : Value → Value}

private theorem visible {v w : Value} (h : lt v w) : RelationalTail.Sep (v.d*w.d) v w := by
  have q := scale (mulPos v.pos w.pos) (show 1≤w.v*v.d-v.v*w.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at q
  exact q

/-- Even the rational endpoint formula need not be chosen canonically:
    ordinary integrability forces all exact formulas to agree pointwise. -/
theorem rational_unique (g : Integrates G a b) (f : RationalExact G a b F)
    (h : RationalExact G a b H) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Same (F x y) (H x y) := by
  have near (j : Int) (hj : 0<j) : Near j (F x y) (H x y) := by
    have hp := mulPos (positive 1) hj
    obtain ⟨i,p⟩ := RationalCancellationTransfer.uniform_strict g f _ hp
    obtain ⟨l,q⟩ := RationalCancellationTransfer.uniform_strict g h _ hp
    let r := i+l
    have d := (OrdinaryTag.supply.mp g.1).2
    obtain ⟨v,read⟩ := OrdinaryTag.make xy (FreeReflection.interior d ax xy yb (fun _ _ _ _ z=>z)) (stage r)
    have bl := OrdinaryTag.embed (positive r) read ax yb
    have u := p r (Nat.le_add_right i l) x y v ax xy yb bl
    exact TubeAtlas.near_join ⟨u.2,u.1⟩ (q r (Nat.le_add_left l i) x y v ax xy yb bl)
  apply anti
  · apply order
    intro bad
    exact (near _ (mulPos (H x y).pos (F x y).pos)).2 (visible bad)
  · apply order
    intro bad
    exact (near _ (mulPos (F x y).pos (H x y).pos)).1 (visible bad)

theorem roster_unique (g : Integrates G a b)
    (f : DiagonalGauge0935.CheckedDiagonal G P a b)
    (h : DiagonalGauge0935.CheckedDiagonal G Q a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Same (CompletedPacket.increment P x y) (CompletedPacket.increment Q x y) :=
  rational_unique g (DiagonalGauge0935.diagonal_exact f g) (DiagonalGauge0935.diagonal_exact h g) ax xy yb

open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (same_trans)

private theorem anchor_cancel (u v : Value) : Same (add (add v (neg u)) u) v := by
  rw [Spike.Stack.symV v (neg u)]
  have e := Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel (neg u) v
  rwa [OrientedCut.involution u] at e

/-- Two exact primitives of the same graph are fixed by one common origin.
    No global equality of the two primitive sources is assumed. -/
theorem anchor_unique (g : Integrates G a b)
    (f : RationalExact G a b (CompletedPacket.increment P))
    (h : RationalExact G a b (CompletedPacket.increment Q))
    (origin : Same (P a) (Q a)) {z : Value} (az : le a z) (zb : le z b) :
    Same (P z) (Q z) := by
  by_cases q : a.v*z.d<z.v*a.d
  · have inc : Same (CompletedPacket.increment P a z) (CompletedPacket.increment Q a z) :=
      rational_unique g f h (refl _) q zb
    have added := GaugeReplay.carryAdd inc origin
    exact same_trans (anchor_cancel (P a) (P z)).symm
      (same_trans added (anchor_cancel (Q a) (Q z)))
  · have za : Same z a := (anti az (order q)).symm
    have l := EndpointMarginals0945.rational_exact_aliases g f az zb za
    have r := EndpointMarginals0945.rational_exact_aliases g h az zb za
    exact same_trans l (same_trans origin r.symm)

#print axioms anchor_unique
#print axioms rational_unique
#print axioms roster_unique
end PrimitiveIncrementUniqueness0950
