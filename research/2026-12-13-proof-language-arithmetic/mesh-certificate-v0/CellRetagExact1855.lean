import AliasTagPrimitiveBridge1850
set_option autoImplicit false
namespace CellRetagExact1855
open ModulusZone (Value)
open CutHost (Point)
open ClosureTag (Inside)
open CutAudit (lt)
open WindowSlope (le)
open RationalDensity (Graph Dense)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open RationalCancellationTransfer (image RationalExact)
open NormalizedSeamQuotients (Unaligned)
open AdjacentSplice (Same)
open OrdinaryTag (Sum ordinary positive_span)
open RelationalTail (Late)
open SignedOrderCore (weak)
open Spike.Stack (transV)
open CompletedPacket (increment)

/-- The replacement tag may depend on the entire cell, not only the
    original tag. Its value must still encode the very same rational. -/
def Local (H G : Graph) (a b : Value) :=
  ∀ x y t w, le a x → le y b → lt x y → le x t → le t y → H t w →
    ∃ u v, le x u ∧ le u y ∧ G u v ∧ Same w v

private theorem recode {G H : Graph} {k : Int} {a b x y v : Value}
    (s : Sum H k x y v) (L : Local H G a b) (ax : le a x) (yb : le y b) :
    ∃ z, Sum G k x y z ∧ Same v z := by
  induction s with
  | leaf xy fine xt ty hh =>
    obtain ⟨u,v,xu,uy,g,e⟩ := L _ _ _ _ ax yb xy xt ty hh
    exact ⟨_,.leaf xy fine xu uy g,GaugeReplay.carryArea rfl rfl e⟩
  | join l r F R =>
    obtain ⟨z,P,E⟩ := F ax (transV (weak (positive_span r)) yb)
    obtain ⟨z',Q,H⟩ := R (transV ax (weak (positive_span l))) yb
    exact ⟨_,.join P Q,GaugeReplay.carryAdd E H⟩

theorem exact_retag {G H : Graph} {a b : Value} {P : Value → Value}
    (m : Local H G a b)
    (E : RationalExact G a b (increment P)) :
    RationalExact H a b (increment P) := by
  intro x y ax xy yb
  have lift {n : Nat} {v : Value} (V : Late (ordinary H x y) n v) :
      ∃ z, Late (ordinary G x y) n z ∧ Same v z := by
    obtain ⟨j,hj,s⟩ := V
    obtain ⟨z,w,e⟩ := recode s m ax yb
    exact ⟨z,⟨j,hj,w⟩,e⟩
  have h := E x y ax xy yb
  constructor
  · intro k hk; obtain ⟨n,N⟩ := h.1 k hk
    refine ⟨n,?_⟩
    intro v u V U bad
    obtain ⟨z,Z,eq⟩ := lift V
    exact N z u Z U (GaugeReplay.carrySep rfl eq bad)
  · intro k hk; obtain ⟨n,N⟩ := h.2 k hk
    refine ⟨n,?_⟩
    intro u v U V bad
    obtain ⟨z,Z,eq⟩ := lift V
    exact N u z U Z (GaugeReplay.carrySep eq rfl bad)

/-- Cellwise retagging, even without shared tag locations or a common
    sampler, identifies primitive increments of two checked quotient trees. -/
theorem congr {a b : Value} {G H : Graph} {P Q : Value → Value}
    (T : Unaligned P G a b) (U : Unaligned Q H a b) (L : Local H G a b)
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    Agree (difference (image P a b Y) (image P a b X))
      (difference (image Q a b Y) (image Q a b X)) := by
  obtain ⟨_,E⟩ := NormalizedSeamQuotients.exact T
  obtain ⟨J,F⟩ := NormalizedSeamQuotients.exact U
  exact ChartFreePrimitiveUniqueness.same_increment J (OrdinaryTag.supply.mp J.1).1
    (exact_retag L E) F x y

#print axioms exact_retag
#print axioms congr
end CellRetagExact1855
