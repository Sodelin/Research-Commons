import OriginalRootReduction2340
import QuotientOrderComparison0000
set_option autoImplicit false
namespace CoefficientPole.NumeratorOrderCatalog0130
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open OriginalRootReduction2340 (basisFromLive)
open NamedMultiplicity2315 (TailAway)
open IntegerPseudoEuclid (Live)

theorem zeroRow (p : Row) : derivativeRow p 0 = p := by cases p; rfl

/-- At a certified denominator root, a live numerator has a unique
    intrinsic order. The first derivative slot at that order comes
    with a positive guard, not merely a denial that it is a root. -/
theorem classified (p q : Row) (P : Live p.num) (Q : Live q.num)
    {a b : Value} (O : WindowSlope.le a b) {X : Family} (D : RootAt q a b X) :
    ∃ l, OrderAt p a b X l ∧ TailAway (derivativeRow p l) a b X ∧
      ((0<l) ↔ RootAt p a b X) ∧ (∀ j, OrderAt p a b X j → j=l) := by
  obtain ⟨l,L,U⟩ := AlgebraicOrderAvailability2355.available q p Q P O D
  have A := (OriginalRootReduction2340.classifyAtOriginal (basisFromLive q Q)
    (derivativeRow p l) O D).resolve_left L.2
  exact ⟨l,L,A,AlgebraicOrderAvailability2355.positiveExactlyRoot p L,U⟩

/-- In Laurent indexing, the first nonzero slot is shifted by k places;
    the order witness determines whether the first survivor is negative. -/
theorem signedIndex (l k : Nat) :
    (((l : Int)-(k : Int)<0) ↔ l<k) ∧
    (((l : Int)-(k : Int)=0) ↔ l=k) ∧
    ((0<(l : Int)-(k : Int)) ↔ k<l) := by
  refine ⟨?_,Int.sub_eq_zero.trans Int.ofNat_inj,?_⟩
  · rw [Int.sub_lt_iff,Int.zero_add,Int.ofNat_lt]
  · have E : (0:Int)=(k : Int)-(k : Int) := (Int.sub_self _).symm
    rw [E]
    rw [Int.sub_lt_sub_right_iff,Int.ofNat_lt]

/-- The signed Laurent index has the same decision boundary as
    finite completion on the original punctured quotient. -/
theorem finiteIffNonnegative (p q : Row) (P : Live p.num) (Q : Live q.num)
    {a b : Value} (O : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    {l k : Nat} (L : OrderAt p a b X l) (K : OrderAt q a b X k) :
    LocalQuotientClassification2335.FiniteCompletion
      (ReducedCompletionAgreement2330.punctured p q a b X) ↔ 0≤(l : Int)-(k : Int) := by
  rw [QuotientOrderComparison0000.finiteExactly p q P Q O D L K]
  exact ⟨fun H => Int.le_of_not_gt (fun E => Nat.not_lt_of_ge H ((signedIndex l k).1.mp E)),
    fun H => Nat.le_of_not_gt (fun E => Int.not_le_of_gt ((signedIndex l k).1.mpr E) H)⟩

theorem divergenceIffNegative (p q : Row) (P : Live p.num) (Q : Live q.num)
    {a b : Value} (O : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    {l k : Nat} (L : OrderAt p a b X l) (K : OrderAt q a b X k) :
    (∀ M : Int, ∃ j, ∀ v, RelationalTail.Late
      (ReducedCompletionAgreement2330.punctured p q a b X) j v → ReducedPoleGrowth2330.Beyond M v) ↔
      (l : Int)-(k : Int)<0 :=
  (QuotientOrderComparison0000.divergentExactly p q P Q O D L K).trans (signedIndex l k).1.symm

#print axioms finiteIffNonnegative
#print axioms divergenceIffNegative
#print axioms zeroRow
#print axioms classified
#print axioms signedIndex
end CoefficientPole.NumeratorOrderCatalog0130
