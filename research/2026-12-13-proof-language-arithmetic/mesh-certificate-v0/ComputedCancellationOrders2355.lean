import CancellationOrder2350
import ResidualPoleOrderCatalog2350
import MasonRawNestedDifference1440
import SharedCarrier2355
set_option autoImplicit false
namespace CoefficientPole.ComputedCancellationOrders2355
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardBezout (intRow)
open RelationalTail (Family)
open WindowSlope (le)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open CancellationOrder2350 (CarrierForm)
open StockPolynomialPacking (Bezout Divides)
open StockSquarefree (Squarefree)
open ListDegree (diffList coefficients)
open IntegerRowArithmetic (product scale scale_eval product_eval)
open PolynomialPowerWronskian (timesPower timesPower_eval)
open IntegerSynthetic (eval)
open MasonRawMultiplicityBasis (Basis powers)
open NamedDerivativeOrder2320 (position otherPowers)
open IntegerVanishing (product_nonzero)

def basisForm {p : Row} (B : Basis p.num) {f : List Int}
    (P : MasonNestedPairwise.Pick f B.rows) : CarrierForm p f (otherPowers 1 P) (1+position P) :=
  ⟨B.l,B.r,B.liveL,B.liveR,fun x => by
    have H := FinitePolynomialPacking.eval_identical _ _ B.coeff x
    rw [scale_eval,scale_eval,NamedDerivativeOrder2320.powers_peel P] at H
    exact H⟩

theorem carrierOfRoot {p : Row} (B : Basis p.num) {a b : Value} (O : le a b)
    {X : Family} (D : RootAt p a b X) :
    ∃ f u n, 0<n ∧ Squarefree f ∧ RootAt (intRow f) a b X ∧
      Nonempty (CarrierForm p f u n × Bezout f u) := by
  obtain ⟨i,I⟩ := NamedRootLabels2315.covers B O X D
  let P := NamedRootLabels2315.pick B.rows i
  exact ⟨_,_,1+position P,by omega,B.squarefree _ (List.getElem_mem i.isLt),I,
    ⟨basisForm B P,NamedDerivativeOrder2320.otherPowersCoprime P 1 B.pairwise⟩⟩

private theorem powNZ (c : Int) (C : c≠0) (n : Nat) : c^n≠0 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Int.pow_succ]
    exact product_nonzero h C

private theorem mulPow (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => simp
  | succ n h => rw [Int.pow_succ,Int.pow_succ,Int.pow_succ,h]; ac_rfl

def shrinkCarrier {p : Row} {f u h : List Int} {n : Nat}
    (J : CarrierForm p f u n) (S : Squarefree f) (U : Bezout f u) (D : Divides h f) :
    CarrierForm p h (timesPower D.q u n) n × Bezout h (timesPower D.q u n) := by
  let l := J.l * D.stock^n
  have C : l≠0 := product_nonzero J.L (powNZ _ D.live n)
  have B := DerivativeQuotient.inheritBezoutClean D (StockEuclideanTransfer.self u) U
  let T := MasonSquarefreeSplit.split_coprime D S
  have aux (k : Nat) : Bezout h (timesPower D.q u k) := by
    induction k with
    | zero => exact B
    | succ k ih =>
      exact RationalLinearBezout.swap (RationalLinearBezout.product_left
        (RationalLinearBezout.swap T) (RationalLinearBezout.swap ih))
  refine ⟨⟨l,J.r,C,J.R,?_⟩,aux n⟩
  intro x
  have E := FinitePolynomialPacking.eval_identical _ _ D.exact x
  rw [scale_eval, product_eval] at E
  unfold l
  calc
    _ = D.stock^n*(J.l*eval x p.num) := by ac_rfl
    _ = D.stock^n*(J.r*eval x (timesPower f u n)) := by rw [J.evalEq]
    _ = J.r*((D.stock*eval x f)^n*eval x u) := by rw [timesPower_eval,mulPow]; ac_rfl
    _ = J.r*((eval x h*eval x D.q)^n*eval x u) := by rw [E]
    _ = _ := by simp only [timesPower_eval,mulPow]; ac_rfl

def orderZeroForm (p : Row) (f : List Int) : CarrierForm p f p.num 0 :=
  ⟨1,1,by decide,by decide,fun _ => rfl⟩

/-- When only one product factor is a root, shrink that factor's carrier
    by the gcd against the nonroot. The remaining carrier still vanishes. -/
theorem removeNonroot {p : Row} {f : List Int} (S : Squarefree f)
    {a b : Value} (O : le a b) {X : Family} (F : RootAt (intRow f) a b X)
    (P : ¬RootAt p a b X) :
    RootAt (intRow (ActualStockGcd.common_receipts f p.num).1.q) a b X := by
  let D := ActualStockGcd.common_receipts f p.num
  let G := RationalReduction2325.quotient (p:=intRow f) D.1
  have C := MasonSquarefreeSplit.split_coprime D.1 S
  rcases NamedMultiplicity2315.coprime_tailAway C O F.1 with A | H
  · have E (x : Value) :
        AdjacentSplice.Same (MasonGuardRational.read (intRow f) x)
          (RealLinear.mul (MasonGuardRational.read G.quotient x)
            (MasonGuardRational.read (intRow (IntegerPseudoEuclid.combine f p.num).row) x)) :=
      AdjacentSplice.same_trans (MasonGuardRational.literal G x)
        (by simp [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm])
    exact (NamedDerivativeOrder2320.arbitraryStock G.quotient).mp
      (RationalReduction2325.peelRoot E F A)
  · exact False.elim (P (NamedMultiplicity2315.divisor_root
      (RationalReduction2325.quotient (p:=p) D.2)
      (RationalReduction2325.peelRoot (MasonGuardRational.literal G) F
        (ResidualNumeratorApart2330.stockTail G.quotient H))))

theorem bothRoots {p f : Row} (J : MasonLiteralRationalLcm.QDiv f p)
    (P : IntegerPseudoEuclid.Live f.num) (Q : IntegerPseudoEuclid.Live J.quotient.num)
    {a b : Value} (O : le a b) {X : Family}
    (F : RootAt f a b X) (G : RootAt J.quotient a b X) :
    ∃ m n, 0<m ∧ 0<n ∧ OrderAt f a b X m ∧ OrderAt J.quotient a b X n ∧
      OrderAt p a b X (m+n) := by
  obtain ⟨h,u,m,M,S,H,⟨L,HU⟩⟩ := carrierOfRoot (OriginalRootReduction2340.basisFromLive _ P) O F
  obtain ⟨k,v,n,N,T,K,⟨V,KV⟩⟩ := carrierOfRoot (OriginalRootReduction2340.basisFromLive _ Q) O G
  let D := ActualStockGcd.common_receipts h k
  let A := shrinkCarrier L S HU D.1
  let B := shrinkCarrier V T KV D.2
  have R := SharedCarrier2355.overlap h k S O H K
  exact ⟨m,n,M,N,CancellationOrder2350.literalAdditive J A.1 B.1
    (SharedCarrier2355.divisorSimple D.1 S) A.2 B.2 O R⟩

theorem factorOnly {p f : Row} (J : MasonLiteralRationalLcm.QDiv f p)
    (P : IntegerPseudoEuclid.Live f.num) {a b : Value} (O : le a b) {X : Family}
    (F : RootAt f a b X) (G : ¬RootAt J.quotient a b X) :
    ∃ m, 0<m ∧ OrderAt f a b X m ∧ OrderAt J.quotient a b X 0 ∧ OrderAt p a b X (m+0) := by
  obtain ⟨h,u,m,M,S,H,⟨L,HU⟩⟩ := carrierOfRoot (OriginalRootReduction2340.basisFromLive _ P) O F
  let D := ActualStockGcd.common_receipts h J.quotient.num
  let E := MasonSquarefreeSplit.swapped D.1
  let A := shrinkCarrier L S HU E
  exact ⟨m,M,CancellationOrder2350.literalAdditive J A.1 (orderZeroForm _ _)
    (SharedCarrier2355.divisorSimple E S) A.2
    (OriginalRootReduction2340.residualVsWhole h J.quotient.num S) O (removeNonroot S O H G)⟩

theorem quotientOnly {p f : Row} (J : MasonLiteralRationalLcm.QDiv f p)
    (Q : IntegerPseudoEuclid.Live J.quotient.num) {a b : Value} (O : le a b) {X : Family}
    (F : ¬RootAt f a b X) (G : RootAt J.quotient a b X) :
    ∃ n, 0<n ∧ OrderAt f a b X 0 ∧ OrderAt J.quotient a b X n ∧ OrderAt p a b X (0+n) := by
  obtain ⟨h,u,n,N,S,H,⟨L,HU⟩⟩ := carrierOfRoot (OriginalRootReduction2340.basisFromLive _ Q) O G
  let D := ActualStockGcd.common_receipts h f.num
  let E := MasonSquarefreeSplit.swapped D.1
  let A := shrinkCarrier L S HU E
  exact ⟨n,N,CancellationOrder2350.literalAdditive J (orderZeroForm _ _) A.1
    (SharedCarrier2355.divisorSimple E S)
    (OriginalRootReduction2340.residualVsWhole h f.num S) A.2 O (removeNonroot S O H F)⟩

/-- Actual cancellation: the original derivative order is the sum of the
    common and surviving orders at each original named denominator root.
    No shared carrier or order witness is supplied by the caller. -/
theorem actual (p q : Row) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (O : le a b) {X : Family} (Z : RootAt q a b X) :
    let R := RationalReduction2325.reduce p q Q
    ∃ m n, 0<m+n ∧ OrderAt R.common a b X m ∧ OrderAt (RationalReduction2325.residualDen R) a b X n ∧
      OrderAt q a b X (m+n) := by
  let R := RationalReduction2325.reduce p q Q
  let J := R.denominator
  have L : IntegerPseudoEuclid.Live R.common.num := IntegerPseudoEuclid.combine_live _ _ (.inr Q)
  have H := ResidualPoleOrderCatalog2350.residualLive R Q
  let B := OriginalRootReduction2340.basisFromLive q Q
  rcases OriginalRootReduction2340.quotientClassify B R O Z with D | A
  · rcases OriginalRootReduction2340.classifyAtOriginal B R.common O Z with C | W
    · obtain ⟨m,n,M,N,U,V,T⟩ := bothRoots J L H O C D.1
      exact ⟨m,n,by omega,U,V,T⟩
    · obtain ⟨n,N,U,V,T⟩ := quotientOnly J H O
        (fun C => RationalReduction2325.rootNotApart O C W) D.1
      exact ⟨0,n,by omega,U,V,T⟩
  · obtain ⟨m,M,U,V,T⟩ := factorOnly J L O A.1.1 A.2
    exact ⟨m,0,by omega,U,V,T⟩

#print axioms actual
#print axioms bothRoots
#print axioms factorOnly
#print axioms quotientOnly
#print axioms carrierOfRoot
#print axioms shrinkCarrier
#print axioms removeNonroot
end CoefficientPole.ComputedCancellationOrders2355
