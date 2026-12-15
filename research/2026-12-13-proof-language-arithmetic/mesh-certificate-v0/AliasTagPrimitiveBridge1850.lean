import HybridPrimitiveBridge1845
set_option autoImplicit false
namespace AliasTagPrimitiveBridge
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

private theorem recode {G H : Graph} {k : Int} {x y v : Value}
    (s : Sum H k x y v)
    (m : ∀ t w, le x t → le t y → H t w → ∃ u, G t u ∧ Same w u) :
    ∃ z, Sum G k x y z ∧ Same v z := by
  induction s with
  | leaf xy fine xt ty hh =>
    obtain ⟨u,g,e⟩ := m _ _ xt ty hh
    exact ⟨_,.leaf xy fine xt ty g,GaugeReplay.carryArea rfl rfl e⟩
  | join l r L R =>
    obtain ⟨z,P,E⟩ := L (fun t w xt ts Hw => m t w xt (transV ts (weak (positive_span r))) Hw)
    obtain ⟨z',Q,F⟩ := R (fun t w st ty Hw => m t w (transV (weak (positive_span l)) st) ty Hw)
    exact ⟨_,.join P Q,GaugeReplay.carryAdd E F⟩

theorem exact_retag {G H : Graph} {a b : Value} {P : Value → Value}
    (m : ∀ t w, le a t → le t b → H t w → ∃ u, G t u ∧ Same w u)
    (E : RationalExact G a b (increment P)) :
    RationalExact H a b (increment P) := by
  intro x y ax xy yb
  have lift {n : Nat} {v : Value} (V : Late (ordinary H x y) n v) :
      ∃ z, Late (ordinary G x y) n z ∧ Same v z := by
    obtain ⟨j,hj,s⟩ := V
    obtain ⟨z,w,e⟩ := recode s (fun t w xt ty g=>m t w (transV ax xt) (transV ty yb) g)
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

def common (G H : Graph) : Graph := fun t w => G t w ∧ ∃ u, H t u ∧ Same w u

/-- Different encodings of a dense common set of readouts suffice;
    the two derivative graphs may be literally disjoint. -/
theorem congr {a b : Value} {P Q : Value → Value} {G H : Graph}
    (T : Unaligned P G a b) (U : Unaligned Q H a b) (D : Dense (common G H) a b)
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    Agree (difference (image P a b Y) (image P a b X))
      (difference (image Q a b Y) (image Q a b X)) := by
  obtain ⟨g,e⟩ := NormalizedSeamQuotients.exact T
  obtain ⟨_,f⟩ := NormalizedSeamQuotients.exact U
  have ab := (OrdinaryTag.supply.mp g.1).1
  have I := (SparseQuotientDirected.sparse_tree T D (fun _ _ _ _ h => h.1) x y).1
  exact ChartFreePrimitiveUniqueness.same_increment I ab
    (SparseQuotientDirected.exact_thin (fun _ _ _ _ h => h.1) e)
    (exact_retag (fun _ _ _ _ h => h.2) f) x y

#print axioms exact_retag
#print axioms congr
end AliasTagPrimitiveBridge
