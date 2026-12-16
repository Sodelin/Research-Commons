import GcdOrderMin2355
import AlgebraicOrderAvailability2355
set_option autoImplicit false
namespace CoefficientPole.QuotientOrderComparison0000
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RationalReduction2325 (reduce residualDen residualNum)
open IntegerPseudoEuclid (Live)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open RelationalTail (Family Late)
open ReducedCompletionAgreement2330 (punctured)
open LocalQuotientClassification2335 (FiniteCompletion)
open ReducedPoleGrowth2330 (Beyond)

theorem exactDifference (p q t : Row) (P : Live p.num) (Q : Live q.num) (T : Live t.num)
    {a b : Value} (AB : WindowSlope.le a b) {X : Family} (D : RootAt t a b X)
    {m n : Nat} (M : OrderAt p a b X m) (N : OrderAt q a b X n) :
    let R := reduce p q Q
    OrderAt R.common a b X (min m n) ∧
      OrderAt (residualNum R) a b X (m-n) ∧ OrderAt (residualDen R) a b X (n-m) := by
  obtain ⟨i,j,I,J,A,B,C⟩ := GcdOrderMin2355.atAlgebraic p q t P Q T AB D
  have U := IntrinsicRootOrder2320.unique I M
  have V := IntrinsicRootOrder2320.unique J N
  subst i
  subst j
  exact ⟨A,B,C⟩

/-- Read the singularity directly from the two original derivative
    orders, without calculating a metric rate. -/
theorem finiteExactly (p q : Row) (P : Live p.num) (Q : Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    {m n : Nat} (M : OrderAt p a b X m) (N : OrderAt q a b X n) :
    FiniteCompletion (punctured p q a b X) ↔ n≤m :=
  (AlgebraicOrderAvailability2355.completionExactlyOrderZero p q Q AB D
    (exactDifference p q q P Q Q (SignedOrderCore.weak AB) D M N).2.2).trans
    Nat.sub_eq_zero_iff_le

theorem divergentExactly (p q : Row) (P : Live p.num) (Q : Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    {m n : Nat} (M : OrderAt p a b X m) (N : OrderAt q a b X n) :
    (∀ M : Int, ∃ j, ∀ v, Late (punctured p q a b X) j v → Beyond M v) ↔ m<n := by
  apply (AlgebraicOrderAvailability2355.divergenceExactlyPositiveOrder p q Q AB D
    (exactDifference p q q P Q Q (SignedOrderCore.weak AB) D M N).2.2).trans
  exact ⟨fun H => by omega,fun H => by omega⟩

theorem taggedOrderDifference {p q : Row} (P : Live p.num) {Q : Live q.num}
    {a b : Value} {AB : WindowSlope.le a b}
    (e : ResidualPoleOrderCatalog2350.Entry p q Q a b AB) {X : Family}
    (H : LabeledRootCatalog2320.TaggedRoot e X)
    {m n : Nat} (M : OrderAt p a b X m) (N : OrderAt q a b X n) :
    MultiplicityLedger2315.weight e.1=n-m := by
  have D := (ResidualPoleOrderCatalog2350.tagged e H).2
  exact IntrinsicRootOrder2320.unique D.2.2.1
    (exactDifference p q q P Q Q AB D.1 M N).2.2

#print axioms exactDifference
#print axioms finiteExactly
#print axioms divergentExactly
#print axioms taggedOrderDifference
end CoefficientPole.QuotientOrderComparison0000
