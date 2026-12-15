import PrimitiveIncrementUniqueness0950
import PiecewiseCheckedQuotient
set_option autoImplicit false
namespace RepresentedPrimitiveUniqueness0955
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutHost (Point)
open WindowSlope (le)
open RelationalTail (Late Supply Lower Upper Cauchy)
open NamedGraph (Agree)
open RationalCancellationTransfer (image RationalExact)
open NamedWindowTransfer (restrict)
open OrdinaryFreeSeam (Integrates)
open RealWindow (Span)
open RationalDensity (Graph)
open SignedOrderCore PairArithmetic
variable {P Q : Value → Value} {a b : Value} {T X Y : Point} {G : Graph}

private theorem same_value (g : Integrates G a b)
    (p : RationalExact G a b (CompletedPacket.increment P))
    (q : RationalExact G a b (CompletedPacket.increment Q))
    (origin : Same (P a) (Q a)) {x : Value} (l : le a x) (r : le x b) :
    Same (P x) (Q x) :=
  PrimitiveIncrementUniqueness0950.anchor_unique g p q origin l r

private theorem mapped_supply (s : Supply (restrict a b T)) :
    Supply (image P a b T) := by
  intro n
  obtain ⟨v,i,ni,h⟩ := s n
  exact ⟨P v,i,ni,v,h,rfl⟩

/-- Pointwise rational equality on the ambient window transports Cauchy
    control and mutual agreement to the completed value, for all late names. -/
theorem by_rational (point : ∀ x, le a x → le x b → Same (P x) (Q x))
    (c : Cauchy (image P a b T)) : Agree (image P a b T) (image Q a b T) := by
  constructor <;> intro j hj <;> obtain ⟨n,h⟩ := c j hj
  · refine ⟨n,?_⟩
    rintro _ _ hx ⟨i,ni,y,t,rfl⟩ e
    exact h _ _ hx ⟨i,ni,y,t,rfl⟩ (GaugeReplay.carrySep (point y t.2.1 t.2.2).symm rfl e)
  · refine ⟨n,?_⟩
    rintro _ _ ⟨i,ni,x,t,rfl⟩ hy e
    exact h _ _ ⟨i,ni,x,t,rfl⟩ hy (GaugeReplay.carrySep rfl (point x t.2.1 t.2.2).symm e)

theorem endpoint_unique (g : Integrates G a b)
    (p : RationalExact G a b (CompletedPacket.increment P))
    (q : RationalExact G a b (CompletedPacket.increment Q))
    (origin : Same (P a) (Q a)) (s : Span a b X Y) :
    Agree (image P a b X) (image Q a b X) ∧
    Agree (image P a b Y) (image Q a b Y) := by
  have point : ∀ z, le a z → le z b → Same (P z) (Q z) := fun _ l r=>same_value g p q origin l r
  obtain ⟨cx,cy⟩ := EndpointMarginals0945.rational_exact_marginals g s p
  exact ⟨by_rational point cx,by_rational point cy⟩

theorem endpoint_tests (g : Integrates G a b)
    (p : RationalExact G a b (CompletedPacket.increment P))
    (q : RationalExact G a b (CompletedPacket.increment Q))
    (origin : Same (P a) (Q a)) (s : Span a b X Y) (v : Value) :
    ((Lower (image P a b X) v ↔ Lower (image Q a b X) v) ∧
      (Upper (image P a b X) v ↔ Upper (image Q a b X) v)) ∧
    ((Lower (image P a b Y) v ↔ Lower (image Q a b Y) v) ∧
      (Upper (image P a b Y) v ↔ Upper (image Q a b Y) v)) := by
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 s
  have e := endpoint_unique g p q origin s
  exact ⟨FixedSorted.both (mapped_supply sx) (mapped_supply sx) e.1 v,
    FixedSorted.both (mapped_supply sy) (mapped_supply sy) e.2 v⟩

open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (same_trans)

private theorem right_cancel (u v : Value) : Same (add (add u v) (neg u)) v :=
  Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel u v

/-- The common anchor can be *any* admitted rational point, not necessarily
    the lower boundary. Both sides are recovered from the same exact law. -/
theorem arbitrary_rational_anchor (g : Integrates G a b)
    (p : RationalExact G a b (CompletedPacket.increment P))
    (q : RationalExact G a b (CompletedPacket.increment Q))
    {c : Value} (ac : le a c) (cb : le c b) (anchor : Same (P c) (Q c))
    {z : Value} (az : le a z) (zb : le z b) : Same (P z) (Q z) := by
  by_cases ltcz : c.v*z.d<z.v*c.d
  · have inc : Same (CompletedPacket.increment P c z) (CompletedPacket.increment Q c z) :=
      PrimitiveIncrementUniqueness0950.rational_unique g p q ac ltcz zb
    have add_anchor (u v : Value) : Same (add (add v (neg u)) u) v := by
      rw [Spike.Stack.symV v (neg u)]
      have e := right_cancel (neg u) v
      rwa [OrientedCut.involution u] at e
    exact same_trans (add_anchor (P c) (P z)).symm
      (same_trans (GaugeReplay.carryAdd inc anchor) (add_anchor (Q c) (Q z)))
  by_cases ltzc : z.v*c.d<c.v*z.d
  · have inc : Same (CompletedPacket.increment P z c) (CompletedPacket.increment Q z c) :=
      PrimitiveIncrementUniqueness0950.rational_unique g p q az ltzc cb
    have k := same_trans (right_cancel (P c) (neg (P z))).symm
      (same_trans (GaugeReplay.carryAdd inc (WindowPacket.neg_same anchor))
        (right_cancel (Q c) (neg (Q z))))
    have h := WindowPacket.neg_same k
    rwa [OrientedCut.involution (P z),OrientedCut.involution (Q z)] at h
  have e : Same z c := anti (order ltcz) (order ltzc)
  exact same_trans (EndpointMarginals0945.rational_exact_aliases g p az zb e)
    (same_trans anchor (EndpointMarginals0945.rational_exact_aliases g q az zb e).symm)

theorem arbitrary_represented_anchor (g : Integrates G a b)
    (p : RationalExact G a b (CompletedPacket.increment P))
    (q : RationalExact G a b (CompletedPacket.increment Q))
    {c : Value} (ac : le a c) (cb : le c b) (anchor : Same (P c) (Q c))
    (s : Span a b X Y) :
    Agree (image P a b X) (image Q a b X) ∧
    Agree (image P a b Y) (image Q a b Y) :=
  endpoint_unique g p q (arbitrary_rational_anchor g p q ac cb anchor (refl _)
    (Spike.Stack.transV ac cb)) s

/-- Independent proof trees for one derivative graph have identical endpoint
    values at every represented subspan once a single rational anchor is fixed. -/
theorem checked_endpoint_unique (p : PiecewiseCheckedQuotient.Checked P G a b)
    (q : PiecewiseCheckedQuotient.Checked Q G a b)
    {c : Value} (ac : le a c) (cb : le c b) (anchor : Same (P c) (Q c))
    (s : Span a b X Y) :
    Agree (image P a b X) (image Q a b X) ∧
    Agree (image P a b Y) (image Q a b Y) :=
  arbitrary_represented_anchor (PiecewiseCheckedQuotient.quotient_exact p).1
    (PiecewiseCheckedQuotient.quotient_exact p).2 (PiecewiseCheckedQuotient.quotient_exact q).2 ac cb anchor s

#print axioms checked_endpoint_unique
#print axioms arbitrary_rational_anchor
#print axioms arbitrary_represented_anchor
#print axioms by_rational
#print axioms endpoint_unique
#print axioms endpoint_tests
end RepresentedPrimitiveUniqueness0955
