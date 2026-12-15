import CancellationOrder2350
set_option autoImplicit false
namespace CoefficientPole.SharedCarrier2355
open ModulusZone (Value)
open MasonGuardBezout (intRow)
open WindowSlope (le)
open RelationalTail (Family)
open NamedRootUniquenessInterface2225 (RootAt)
open StockPolynomialPacking (Bezout Divides)
open StockSquarefree (Squarefree)
open IntegerPseudoEuclid (combine)
open ListDegree (diffList)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale product plus eval_identifies scale_eval product_eval plus_eval scale_coeff)

private theorem scalar (x c : Int) : eval x [c]=c := by
  change c+x*0=c
  rw [Int.mul_zero,Int.add_zero]

/-- The formal derivative Bézout witness passes to every stocked divisor. -/
def divisorSimple {d f : List Int} (D : Divides d f) (F : Squarefree f) : Bezout d (diffList d) := by
  let J := IntegerPseudoEuclid.constant_bezout f (diffList f) ((ListDegree.last_exact _ _).mp F)
  let u := plus (product D.q J.u) (product (diffList D.q) J.v)
  let v := product D.q J.v
  refine ⟨D.stock*J.stock,IntegerVanishing.product_nonzero D.live J.live,u,v,?_⟩
  apply eval_identifies
  intro x
  rw [plus_eval,product_eval,product_eval,scalar]
  have A := FinitePolynomialPacking.eval_identical _ _ D.exact x
  rw [scale_eval,product_eval] at A
  have B := FinitePolynomialPacking.eval_identical _ _ (ActualStockGcdAlias.diff_alias D.exact) x
  have C := FinitePolynomialPacking.eval_identical (diffList (scale D.stock f))
      (scale D.stock (diffList f))
      (fun i => (ActualStockScale.diff_scaled (scale_coeff _ f) i).trans (scale_coeff _ _ _).symm) x
  rw [C,scale_eval,PolynomialPowerWronskian.dprod_eval] at B
  have E := FinitePolynomialPacking.eval_identical _ _ J.exact x
  rw [plus_eval,product_eval,product_eval,scalar] at E
  unfold u v
  rw [plus_eval,product_eval,product_eval,product_eval]
  calc
    _ = (eval x d*eval x D.q)*eval x J.u +
          (eval x (diffList d)*eval x D.q + eval x d*eval x (diffList D.q))*eval x J.v := by
        rw [Int.mul_add,Int.add_mul]
        have L : eval x (diffList d)*(eval x D.q*eval x J.v) =
            eval x (diffList d)*eval x D.q*eval x J.v := by ac_rfl
        have R : eval x d*(eval x (diffList D.q)*eval x J.v) =
            eval x d*eval x (diffList D.q)*eval x J.v := by ac_rfl
        rw [L,R,Int.mul_assoc (eval x d) (eval x D.q)]
        omega
    _ = _ := by rw [←A,←B,Int.mul_assoc,Int.mul_assoc,←Int.mul_add,E]

private theorem sw (x y : Value) :
    AdjacentSplice.Same (RealLinear.mul x y) (RealLinear.mul y x) := by
  simp [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm]

/-- Both independently selected layer roots force a root of the computed gcd
    at the original name: an apart gcd would give a root of a cofactor which
    is coprime to the entire other input. -/
theorem overlap (f g : List Int) (F : Squarefree f)
    {a b : Value} (AB : le a b) {X : Family}
    (R : RootAt (intRow f) a b X) (S : RootAt (intRow g) a b X) :
    RootAt (intRow (combine f g).row) a b X := by
  let c := (combine f g).row
  let D := ActualStockGcd.common_receipts f g
  let J : MasonLiteralRationalLcm.QDiv (intRow c) (intRow f) :=
    RationalReduction2325.quotient D.1
  rcases OriginalRootReduction2340.atSquarefreeRoot (intRow f) F (intRow c) AB R with H|H
  · exact H
  · have Z : RootAt J.quotient a b X := RationalReduction2325.peelRoot
      (fun x => AdjacentSplice.same_trans (MasonGuardRational.literal J x) (sw _ _)) R H
    have A : RootAt (intRow D.1.q) a b X :=
      (NamedDerivativeOrder2320.arbitraryStock J.quotient).mp Z
    exact False.elim (NamedMultiplicity2315.coprime_disjoint
      (OriginalRootReduction2340.residualVsWhole f g F) AB A S)

theorem overlapOne (f g : List Int) (F : Squarefree f) {a b : Value} (AB : le a b)
    {X : Family} (R : RootAt (intRow f) a b X)
    (N : ¬RootAt (intRow g) a b X) :
    let D := ActualStockGcd.common_receipts f g
    RootAt (intRow D.1.q) a b X := by
  let c := (combine f g).row
  let D := ActualStockGcd.common_receipts f g
  let J : MasonLiteralRationalLcm.QDiv (intRow c) (intRow f) :=
    RationalReduction2325.quotient D.1
  let K : MasonLiteralRationalLcm.QDiv (intRow c) (intRow g) :=
    RationalReduction2325.quotient D.2
  rcases OriginalRootReduction2340.atSquarefreeRoot (intRow f) F (intRow c) AB R with H|H
  · exact (N (NamedMultiplicity2315.divisor_root K H)).elim
  · have Z : RootAt J.quotient a b X := RationalReduction2325.peelRoot
      (fun x => AdjacentSplice.same_trans (MasonGuardRational.literal J x) (sw _ _)) R H
    exact (NamedDerivativeOrder2320.arbitraryStock J.quotient).mp Z

#print axioms divisorSimple
#print axioms overlap
#print axioms overlapOne
end CoefficientPole.SharedCarrier2355
