import RemovableLocalGuard2335
import MasonSquarefreeSplit1435
set_option autoImplicit false
namespace CoefficientPole.OriginalRootReduction2340
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardBezout (intRow)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonLiteralRationalLcm (QDiv)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedMultiplicity2315 (TailAway coprime_tailAway divisor_root)
open RelationalTail (Family)
open WindowSlope (le)
open IntegerPseudoEuclid (combine Live)
open IntegerRowArithmetic (product scale scale_eval product_eval eval_identifies)
open IntegerSynthetic (eval)
open StockPolynomialPacking (Divides Bezout)

theorem squarefree_live (S : List Int) (H : StockSquarefree.Squarefree S) : Live S := by
  have K := MasonCoprimeGuard.bezout_live
    (IntegerPseudoEuclid.constant_bezout S (ListDegree.diffList S) ((ListDegree.last_exact _ _).mp H))
  rcases K with K|⟨i,I⟩
  · exact K
  · refine ⟨i+1,fun N => I ?_⟩
    rw [ListDegree.diff_coeff]
    change Int.ofNat (i+1)*ListDegree.coefficients S (i+1)=0
    rw [N,Int.mul_zero]

def intoScale (q : List Int) (s : Int) : Divides q (scale s q) :=
  ⟨1,by decide,[s],by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,scale_eval,product_eval]
    simp [eval,Int.mul_comm]⟩

/-- Once the gcd is removed from a squarefree row, its remaining factor
    is coprime to the entire comparison target, not only its residual. -/
def residualVsWhole (s t : List Int) (S : StockSquarefree.Squarefree s) :
    let D := ActualStockGcd.common_receipts s t
    Bezout D.1.q t := by
  let D := ActualStockGcd.common_receipts s t
  let A := D.1
  let B := D.2
  let E := StockComputedCofactors.cofactors s t (.inl (squarefree_live s S))
  let H := RationalLinearBezout.product_left (MasonSquarefreeSplit.split_coprime A S)
    (RationalLinearBezout.swap E)
  let T := StockSquarefree.transport
    (fun x => (FinitePolynomialPacking.eval_identical _ _ B.exact x).symm)
    (RationalLinearBezout.swap H)
  exact DerivativeQuotient.inheritBezoutClean (StockEuclideanTransfer.self A.q) (intoScale t B.stock) T

private theorem sw (x y : Value) :
    AdjacentSplice.Same (RealLinear.mul x y) (RealLinear.mul y x) := by
  simp [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm]

/-- A known named zero of a squarefree row is a finite algebraic
    discriminator for any other polynomial, without real equality. -/
theorem atSquarefreeRoot (s : Row) (S : StockSquarefree.Squarefree s.num) (t : Row)
    {a b : Value} (O : le a b) {X : Family} (R : RootAt s a b X) :
    RootAt t a b X ∨ TailAway t a b X := by
  let g := (combine s.num t.num).row
  let D := ActualStockGcd.common_receipts s.num t.num
  let HS : QDiv (intRow g) s := RationalReduction2325.quotient D.1
  let HT : QDiv (intRow g) t := RationalReduction2325.quotient D.2
  have C : Bezout g D.1.q := MasonSquarefreeSplit.split_coprime D.1 S
  rcases coprime_tailAway C O R.1 with G|H
  · have L : RootAt HS.quotient a b X :=
      RationalReduction2325.peelRoot (fun x => AdjacentSplice.same_trans
        (MasonGuardRational.literal HS x) (sw _ _)) R G
    have A := (NamedDerivativeOrder2320.arbitraryStock HS.quotient).mp L
    have B := coprime_tailAway (residualVsWhole s.num t.num S) O R.1
    exact Or.inr (ResidualNumeratorApart2330.stockTail t
      (B.resolve_left (RationalReduction2325.rootNotApart O A)))
  · have T : TailAway HS.quotient a b X := ResidualNumeratorApart2330.stockTail HS.quotient H
    exact Or.inl (divisor_root HT (RationalReduction2325.peelRoot
      (fun x => MasonGuardRational.literal HS x) R T))

theorem classifyAtOriginal {p : Row} (B : Basis p.num) (t : Row)
    {a b : Value} (O : le a b) {X : Family} (R : RootAt p a b X) :
    RootAt t a b X ∨ TailAway t a b X :=
  atSquarefreeRoot (support B)
    (MasonSupportBezout.squarefreeProduct B.pairwise B.squarefree) t O
    ((NamedRootUniquenessInterface2225.root_transfer B a b X).mpr R)

theorem quotientClassify {p q : Row} (B : Basis q.num) (R : RationalReduction2325.Result p q)
    {a b : Value} (O : le a b) {X : Family} (D : RootAt q a b X) :
    (RootAt (RationalReduction2325.residualDen R) a b X ∧
      ¬RootAt (RationalReduction2325.residualNum R) a b X) ∨
    (RationalReduction2325.Removable R a b X ∧
      ¬RootAt (RationalReduction2325.residualDen R) a b X) :=
  RationalReduction2325.classify R O D (classifyAtOriginal B (RationalReduction2325.residualDen R) O D)

def basisFromLive (q : Row) (Q : Live q.num) : Basis q.num :=
  match MasonBasisCoverage.classify q.num with
  | .identicallyZero Z _ => False.elim (by obtain ⟨n,N⟩ := Q; exact N (Z n))
  | .nonzero _ _ B _ => B

/-- Pointwise classification at an existing denominator root is assembled
    from the computed basis and gcd. The pole statement is absolute
    divergence along all late readings of the ORIGINAL punctured domain. -/
theorem resolved (p q : Row) (Q : Live q.num) {a b : Value} (O : CutAudit.lt a b)
    {X : Family} (D : RootAt q a b X) :
    let R := RationalReduction2325.reduce p q Q
    (RootAt (RationalReduction2325.residualDen R) a b X ∧
      RelationalTail.Supply (ReducedCompletionAgreement2330.punctured p q a b X) ∧
      (∀ M : Int, ∃ n, ∀ v, RelationalTail.Late
        (ReducedCompletionAgreement2330.punctured p q a b X) n v → ReducedPoleGrowth2330.Beyond M v)) ∨
    (RationalReduction2325.Removable R a b X ∧ ∃ u v k,
      le a u ∧ CutAudit.lt u v ∧ le v b ∧ NamedContinuity.Center u v X ∧
      LocalizedQuotientExtension2335.Captures a b u v X ∧ 0<k ∧
      BernsteinLocalMargin2140.NamedAway (RationalReduction2325.residualDen R) u v k ∧
      RelationalTail.Supply (ReducedCompletionAgreement2330.punctured p q a b X) ∧
      NamedGraph.Agree (ReducedCompletionAgreement2330.punctured p q a b X)
        (ReducedCompletionAgreement2330.reduced R u v X)) := by
  let R := RationalReduction2325.reduce p q Q
  have E := quotientClassify (basisFromLive q Q) R (Int.le_of_lt O) D
  exact E.elim (fun V => Or.inl ⟨V.1,ActualQuotientSingularity2330.actualPole R Q O V.1⟩)
    (fun H => Or.inr ⟨H.1,RemovableLocalGuard2335.localRemovable R Q O H.1⟩)

#print axioms resolved
#print axioms basisFromLive
#print axioms residualVsWhole
#print axioms atSquarefreeRoot
#print axioms classifyAtOriginal
#print axioms quotientClassify
end CoefficientPole.OriginalRootReduction2340
