import MasonIntegralCanonicalGcd1645
import MasonIntegralCanonicalLcm1650
import Init.Data.Nat.Lcm
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralProductLaw
open IntegerRowArithmetic (scale scale_eval product product_eval eval_identifies)
open IntegerSynthetic (eval)
open StockSparseBasis (taggedProduct)
open StockPolynomialContent (content)
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerPseudoEuclid (Live)
open MasonSignedContentReadout (signed)
open MasonContentDivisibilities (actualRows)
open PairArithmetic SignedOrderCore

/-- Unit which makes a live coefficient row positive-leading. -/
def unit (p : List Int) : Int :=
  match lastDegree p with
  | none => 1
  | some n => if 0<coefficients p n then 1 else -1

theorem unit_signed {p : List Int} (P : Live p) : unit p * signed p = (content p : Int) := by
  unfold unit signed
  cases e : lastDegree p with
  | none =>
    obtain ⟨n,z⟩ := P
    have h := last_spec p
    rw [e] at h
    exact False.elim (z (h n))
  | some n =>
    change (if 0<coefficients p n then (1:Int) else -1) *
      (if 0<coefficients p n then Int.ofNat (content p) else -(Int.ofNat (content p))) = Int.ofNat (content p)
    by_cases hp : 0<coefficients p n
    · rw [if_pos hp,if_pos hp,Int.one_mul]
    · rw [if_neg hp,if_neg hp,timesNeg,Int.neg_mul,Int.one_mul,Int.neg_neg]

theorem unit_square (p : List Int) : unit p * unit p = 1 := by
  unfold unit
  cases e : lastDegree p with
  | none => rfl
  | some n =>
    change (if 0<coefficients p n then (1:Int) else -1) *
      (if 0<coefficients p n then (1:Int) else -1)=1
    by_cases H : 0<coefficients p n
    · rw [if_pos H]; decide
    · rw [if_neg H]; decide

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

/-- gcd*LCM reconstructs the positive-leading associate of the original
    integer product; this includes scalar content and signs, not only shape. -/
theorem exact {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    let l := scale (Int.ofNat (Nat.lcm (content p) (content q))) (taggedProduct (actualRows P Q).joinRows)
    ∀ k, coefficients (product (MasonIntegralCanonicalGcd.compute P Q).row l) k =
      coefficients (scale (unit p*unit q) (product p q)) k := by
  dsimp only
  apply eval_identifies
  intro x
  let S := actualRows P Q
  let G := taggedProduct S.meetRows
  let J := taggedProduct S.joinRows
  change eval x (product (scale (Int.ofNat (Nat.gcd (content p) (content q))) G)
      (scale (Int.ofNat (Nat.lcm (content p) (content q))) J)) =
    eval x (scale (unit p*unit q) (product p q))
  have recombine := FinitePolynomialPacking.eval_identical _ _ S.exactProduct x
  rw [product_eval,product_eval] at recombine
  have PA := FinitePolynomialPacking.eval_identical _ _ A.identity x
  have PB := FinitePolynomialPacking.eval_identical _ _ B.identity x
  rw [scale_eval] at PA PB
  rw [product_eval,scale_eval,scale_eval,scale_eval,product_eval,grid,recombine,PA,PB]
  have z : Int.ofNat (Nat.gcd (content p) (content q))*Int.ofNat (Nat.lcm (content p) (content q)) =
    Int.ofNat (content p)*Int.ofNat (content q) :=
      (Int.ofNat_mul _ _).symm.trans ((congrArg Int.ofNat (Nat.gcd_mul_lcm _ _)).trans (Int.ofNat_mul _ _))
  rw [z,grid (signed p) (eval x (taggedProduct A.entries)) (signed q) (eval x (taggedProduct B.entries)),
    ←slide (unit p*unit q)]
  rw [grid (unit p) (unit q) (signed p) (signed q),
    unit_signed (MasonCompactDomain.source_live P),unit_signed (MasonCompactDomain.source_live Q)]
  rfl

/-- The sign receipt also recovers the original product, without loss. -/
theorem restore {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    let l := scale (Int.ofNat (Nat.lcm (content p) (content q))) (taggedProduct (actualRows P Q).joinRows)
    ∀ k, coefficients (scale (unit p*unit q) (product (MasonIntegralCanonicalGcd.compute P Q).row l)) k =
      coefficients (product p q) k := by
  dsimp only
  apply eval_identifies
  intro x
  have H := FinitePolynomialPacking.eval_identical _ _ (exact P Q) x
  rw [scale_eval, H, scale_eval, ←slide, grid (unit p) (unit q) (unit p) (unit q),
    unit_square,unit_square,Int.one_mul,Int.one_mul]

/-- Direct agreement for both actual integer compiler outputs. -/
theorem computed_product {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    ∀ k, coefficients (scale (unit p*unit q)
      (product (MasonIntegralCanonicalGcd.compute P Q).row (MasonIntegralCanonicalLcm.candidate P Q).row)) k =
      coefficients (product p q) k :=
  restore P Q

#print axioms computed_product
#print axioms unit_square
#print axioms restore
#print axioms unit_signed
#print axioms exact
end CoefficientPole.MasonIntegralProductLaw
