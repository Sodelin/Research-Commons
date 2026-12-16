import CompletedPoleLocal0030
import AlgebraicNameRead2340
set_option autoImplicit false
namespace CoefficientPole.IsolatedPoleGuard0035
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedContinuity (Center)
open NamedGraph (Agree)
open RelationalTail (Family Lower Upper)
open WindowSlope (le)
open CutAudit (lt)
open PoleFixture (In)
open BernsteinLocalMargin2140 (NamedAway)
open NamedMultiplicity2315 (TailAway)

private theorem ltLe {x y z : Value} (A : lt x y) (B : le y z) : lt x z :=
  Int.lt_of_not_ge (fun E => Int.not_le_of_gt A (Spike.Stack.transV B E))
private theorem leLt {x y z : Value} (A : le x y) (B : lt y z) : lt x z :=
  Int.lt_of_not_ge (fun E => Int.not_le_of_gt B (Spike.Stack.transV E A))

def Apart (X Y : Family) : Prop :=
  ∃ r : Value, (Upper X r ∧ Lower Y r) ∨ (Lower X r ∧ Upper Y r)

theorem guard (q : Row) {a b : Value} (AB : le a b) {X Y : Family}
    (HX : Center a b X) (HY : Center a b Y)
    (I : ∀ Z, RootAt q a b Z → Agree Z X) (D : Apart X Y) :
    ∃ u v k, le a u ∧ le u v ∧ le v b ∧ Center u v Y ∧
      0<k ∧ NamedAway q u v k ∧ TailAway q a b Y := by
  obtain ⟨r, H | H⟩ := D
  · obtain ⟨s,RS,L⟩ := CleanCut.roundedL HY.1 HY.2.1 H.2
    have SB : le s b := SignedOrderCore.order
      (fun BS => NamedRootPointPanel2235.below_not_lower HY (CutShape.lower_closed (SignedOrderCore.weak BS) L))
    have AS : le a s := SignedOrderCore.order
      (fun SA => RelationalTail.disjoint HX.1 (HX.2.2.1 r (ltLe RS (SignedOrderCore.weak SA))) H.1)
    have CY : Center s b Y := ⟨HY.1,HY.2.1,
      fun _ E => CutShape.lower_closed (SignedOrderCore.weak E) L,HY.2.2.2⟩
    have inc (x : Value) (J : In s b x) : In a b x := ⟨Spike.Stack.transV AS J.1,J.2⟩
    have N : ¬PolynomialDecisionNamed2200.NamedRoot q s b := by
      rintro ⟨Z,CZ,R⟩
      have AZ : Center a b Z := ⟨CZ.1,CZ.2.1,
        fun _ E => CZ.2.2.1 _ (ltLe E AS),CZ.2.2.2⟩
      have E := I Z ((NamedRootWindow2230.root_iff q a b s b Z inc AB SB AZ CZ).mpr ⟨CZ,R⟩)
      exact RelationalTail.disjoint HX.1 (RelationalTail.lower_transfer CZ.1 E.1 (CZ.2.2.1 _ RS)) H.1
    obtain ⟨k,K,G⟩ := (PolynomialDecisionNamed2200.exact q s b SB).mp N
    obtain ⟨n,T⟩ := G Y CY
    have A : TailAway q s b Y := ⟨k,K,n,fun v V => (BernsteinLocalMargin2140.zeroSep k v).mp (T v V)⟩
    exact ⟨s,b,k,AS,SB,SignedOrderCore.refl _,CY,K,G,
      AlgebraicNameRead2340.tailTransfer q SB inc HY CY A⟩
  · obtain ⟨s,SR,U⟩ := CleanCut.roundedU HY.1 HY.2.1 H.2
    have AS : le a s := SignedOrderCore.order
      (fun SA => NamedRootPointPanel2235.above_not_upper HY (CutShape.upper_closed (SignedOrderCore.weak SA) U))
    have SB : le s b := SignedOrderCore.order
      (fun BS => RelationalTail.disjoint HX.1 H.1 (HX.2.2.2 r (leLt (SignedOrderCore.weak BS) SR)))
    have CY : Center a s Y := ⟨HY.1,HY.2.1,HY.2.2.1,
      fun _ E => CutShape.upper_closed (SignedOrderCore.weak E) U⟩
    have inc (x : Value) (J : In a s x) : In a b x := ⟨J.1,Spike.Stack.transV J.2 SB⟩
    have N : ¬PolynomialDecisionNamed2200.NamedRoot q a s := by
      rintro ⟨Z,CZ,R⟩
      have AZ : Center a b Z := ⟨CZ.1,CZ.2.1,CZ.2.2.1,
        fun _ E => CZ.2.2.2 _ (leLt SB E)⟩
      have E := I Z ((NamedRootWindow2230.root_iff q a b a s Z inc AB AS AZ CZ).mpr ⟨CZ,R⟩)
      exact RelationalTail.disjoint CZ.1 (RelationalTail.lower_transfer HX.1 E.2 H.1) (CZ.2.2.2 _ SR)
    obtain ⟨k,K,G⟩ := (PolynomialDecisionNamed2200.exact q a s AS).mp N
    obtain ⟨n,T⟩ := G Y CY
    have A : TailAway q a s Y := ⟨k,K,n,fun v V => (BernsteinLocalMargin2140.zeroSep k v).mp (T v V)⟩
    exact ⟨a,s,k,SignedOrderCore.refl _,AS,SB,CY,K,G,
      AlgebraicNameRead2340.tailTransfer q AS inc HY CY A⟩

#print axioms guard
end CoefficientPole.IsolatedPoleGuard0035
