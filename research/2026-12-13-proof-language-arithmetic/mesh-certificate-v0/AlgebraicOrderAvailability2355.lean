import ResidualPoleOrderCatalog2350
import AlgebraicNameRead2340
import CancellationOrder2350
import ComputedCancellationOrders2355
set_option autoImplicit false
namespace CoefficientPole.AlgebraicOrderAvailability2355
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedMultiplicity2315 (TailAway)
open RationalReduction2325 (reduce residualDen)
open IntegerPseudoEuclid (Live)
open RelationalTail (Family)
open WindowSlope (le)

theorem orderZero (p : Row) {a b : Value} {X : Family} :
    OrderAt p a b X 0 ↔ ¬RootAt p a b X :=
  ⟨fun H => H.2, fun H => ⟨fun _ E => False.elim (Nat.not_lt_zero _ E),H⟩⟩

theorem positiveExactlyRoot (p : Row) {a b : Value} {X : Family} {n : Nat}
    (O : OrderAt p a b X n) :
    0<n ↔ RootAt p a b X := by
  constructor
  · exact O.1 0
  · intro D
    cases n with
    | zero => exact False.elim ((orderZero p).mp O D)
    | succ n => exact Nat.zero_lt_succ n

/-- A known algebraic root supplies a unique finite derivative order for
    every nonzero comparison polynomial, including order zero. -/
theorem available (p q : Row) (P : Live p.num) (Q : Live q.num)
    {a b : Value} (O : le a b) {X : Family} (H : RootAt p a b X) :
    ∃ n, OrderAt q a b X n ∧ ∀ j, OrderAt q a b X j → j=n := by
  rcases AlgebraicNameRead2340.algebraicRead p q O P H with R|A
  · let B := OriginalRootReduction2340.basisFromLive q Q
    obtain ⟨n,N,_⟩ := (NamedRootLabels2315.exactLabel B O X).mp R
    have D := IntrinsicRootOrder2320.labelOrder B O N
    exact ⟨n,D,fun _ J => IntrinsicRootOrder2320.unique J D⟩
  · have D := (orderZero q).mpr (fun R => RationalReduction2325.rootNotApart O R A)
    exact ⟨0,D,fun _ J => IntrinsicRootOrder2320.unique J D⟩

theorem commonLive (p q : Row) (Q : Live q.num) : Live (reduce p q Q).common.num :=
  IntegerPseudoEuclid.combine_live p.num q.num (.inr Q)

/-- The common and residual denominator orders are available without
    supplying either order or a shared-factor witness. This alone does
    not claim the additive relation. -/
theorem inputs (p q : Row) (Q : Live q.num) {a b : Value} (O : le a b)
    {X : Family} (H : RootAt q a b X) :
    let R := reduce p q Q
    ∃ m n, OrderAt R.common a b X m ∧ OrderAt (residualDen R) a b X n ∧
      (∀ j, OrderAt R.common a b X j → j=m) ∧
      (∀ j, OrderAt (residualDen R) a b X j → j=n) := by
  let R := reduce p q Q
  obtain ⟨m,M,U⟩ := available q R.common Q (commonLive p q Q) O H
  obtain ⟨n,N,V⟩ := available q (residualDen R) Q (ResidualPoleOrderCatalog2350.residualLive R Q) O H
  exact ⟨m,n,M,N,U,V⟩

theorem completionExactlyOrderZero (p q : Row) (Q : Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    {n : Nat} (H : OrderAt (residualDen (reduce p q Q)) a b X n) :
    LocalQuotientClassification2335.FiniteCompletion
      (ReducedCompletionAgreement2330.punctured p q a b X) ↔ n=0 := by
  let R := reduce p q Q
  have O := SignedOrderCore.weak AB
  constructor
  · intro F
    have A := (KnownDenominatorSingularity2340.completedExactlyRemovable p q Q AB D).mp F
    exact IntrinsicRootOrder2320.unique H
      ((orderZero _).mpr (fun T => RationalReduction2325.rootNotApart O T A.2.2.2))
  · intro N
    subst n
    have C := (orderZero _).mp H
    have E := OriginalRootReduction2340.classifyAtOriginal
      (OriginalRootReduction2340.basisFromLive q Q) (residualDen R) O D
    exact LocalQuotientClassification2335.finiteOfTailApart R Q AB D.1 (E.resolve_left C)

theorem divergenceExactlyPositiveOrder (p q : Row) (Q : Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    {n : Nat} (H : OrderAt (residualDen (reduce p q Q)) a b X n) :
    (∀ M : Int, ∃ j, ∀ v, RelationalTail.Late
      (ReducedCompletionAgreement2330.punctured p q a b X) j v →
      ReducedPoleGrowth2330.Beyond M v) ↔ 0<n := by
  constructor
  · intro E
    cases n with
    | zero =>
      have F := (completionExactlyOrderZero p q Q AB D H).mpr rfl
      obtain ⟨G,S,_,A⟩ := F
      exact False.elim (EscapingNoCompletion2335.noCompletion
        (ActualQuotientSingularity2330.originalSupply p q Q AB D.1) E S A)
    | succ n => exact Nat.zero_lt_succ n
  · exact fun N => (ActualQuotientSingularity2330.actualPole
      (reduce p q Q) Q AB ((positiveExactlyRoot _ H).mp N)).2

#print axioms completionExactlyOrderZero
#print axioms divergenceExactlyPositiveOrder
theorem productTailAway {p f : Row} (J : MasonLiteralRationalLcm.QDiv f p)
    {a b : Value} {X : Family} (F : TailAway f a b X)
    (G : TailAway J.quotient a b X) : TailAway p a b X := by
  obtain ⟨k,K,i,I⟩ := F
  obtain ⟨m,M,n,N⟩ := G
  have P := Int.mul_pos K M
  refine ⟨k*m,P,i+n,?_⟩
  rintro _ ⟨j,Jj,x,W,C,rfl⟩
  have A := I _ ⟨j,Nat.le_trans (Nat.le_add_right _ _) Jj,x,W,C,rfl⟩
  have B := N _ ⟨j,Nat.le_trans (Nat.le_add_left _ _) Jj,x,W,C,rfl⟩
  exact SquarefreeGuardTransfer.same_away P (MasonGuardRational.literal J x).symm
    (SquarefreeGuardTransfer.away_product K M A B)

theorem positiveSumOrder (p q : Row) (Q : Live q.num) {a b : Value} (O : le a b)
    {X : Family} (D : RootAt q a b X) {m n : Nat}
    (M : OrderAt (reduce p q Q).common a b X m)
    (N : OrderAt (residualDen (reduce p q Q)) a b X n) :
    0<m+n := by
  cases m with
  | succ m => omega
  | zero =>
    cases n with
    | succ n => exact Nat.zero_lt_succ _
    | zero =>
      let R := reduce p q Q
      let A := OriginalRootReduction2340.basisFromLive q Q
      have F := (OriginalRootReduction2340.classifyAtOriginal A R.common O D).resolve_left ((orderZero _).mp M)
      have G := (OriginalRootReduction2340.classifyAtOriginal A (residualDen R) O D).resolve_left ((orderZero _).mp N)
      exact False.elim (RationalReduction2325.rootNotApart O D (productTailAway R.denominator F G))

#print axioms productTailAway
#print axioms positiveSumOrder
/-- The intrinsic residual order is exact subtraction, not an assumed
    size comparison. The common order cannot exceed the original order. -/
theorem subtractOrder (p q : Row) (Q : Live q.num)
    {a b : Value} (O : le a b) {X : Family} (D : RootAt q a b X)
    {m k : Nat} (M : OrderAt (reduce p q Q).common a b X m)
    (K : OrderAt q a b X k) :
    m≤k ∧ OrderAt (residualDen (reduce p q Q)) a b X (k-m) := by
  obtain ⟨l,n,_,L,N,T⟩ := ComputedCancellationOrders2355.actual p q Q O D
  have E : l=m := IntrinsicRootOrder2320.unique L M
  have J : l+n=k := IntrinsicRootOrder2320.unique T K
  have W : k-m=n := by omega
  exact ⟨by omega,W.symm ▸ N⟩

theorem finiteExactlyAllOrderCanceled (p q : Row) (Q : Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    {m k : Nat} (M : OrderAt (reduce p q Q).common a b X m)
    (K : OrderAt q a b X k) :
    LocalQuotientClassification2335.FiniteCompletion
      (ReducedCompletionAgreement2330.punctured p q a b X) ↔ m=k := by
  obtain ⟨W,T⟩ := subtractOrder p q Q (SignedOrderCore.weak AB) D M K
  rw [completionExactlyOrderZero p q Q AB D T]
  exact ⟨fun H => Nat.le_antisymm W (Nat.sub_eq_zero_iff_le.mp H),
    fun E => by rw [E,Nat.sub_self]⟩

#print axioms subtractOrder
#print axioms finiteExactlyAllOrderCanceled
#print axioms orderZero
#print axioms available
#print axioms inputs
end CoefficientPole.AlgebraicOrderAvailability2355
