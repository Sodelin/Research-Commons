import MasonSignedContentReadout1515
set_option autoImplicit false
namespace CoefficientPole.MasonSignedMultiplication
open IntegerRowArithmetic (product product_eval product_coeff eval_identifies)
open IntegerSynthetic (eval)
open ListDegree (coefficients lastDegree last_spec last_exact)
open MasonSignedContentReadout (signed)
open StockPolynomialContent (content)
open PairArithmetic SignedOrderCore

private theorem scan_zero {p : List Int} (H : ∀ k,coefficients p k=0) : lastDegree p=none := by
  cases e : lastDegree p with
  | none => rfl
  | some d => exact False.elim (((last_exact _ _).mp e).2 (H d))

private theorem zero_left {p : List Int} (H : ∀ k,coefficients p k=0) (q : List Int) :
    lastDegree (product p q)=none := by
  apply scan_zero
  apply eval_identifies (product p q) []
  intro x
  have z := FinitePolynomialPacking.eval_identical p [] H x
  change eval x p=0 at z
  rw [product_eval,z,zeroTimes]
  rfl

private theorem zero_right (p : List Int) {q : List Int} (H : ∀ k,coefficients q k=0) :
    lastDegree (product p q)=none := by
  apply scan_zero
  apply eval_identifies (product p q) []
  intro x
  have z := FinitePolynomialPacking.eval_identical q [] H x
  change eval x q=0 at z
  rw [product_eval,z,Int.mul_zero]
  rfl

private theorem negative {a : Int} (n : a≠0) (h : ¬0<a) : a<0 :=
  Int.lt_of_not_ge (fun e=>n (anti (order h) e))

private theorem sign_product {a b : Int} (az : a≠0) (bz : b≠0) (u v : Int) :
    (if 0<a*b then u*v else -(u*v)) =
      (if 0<a then u else -u)*(if 0<b then v else -v) := by
  by_cases A : 0<a
  · by_cases B : 0<b
    · rw [if_pos A,if_pos B,if_pos (mulPos A B)]
    · have n := Int.mul_neg_of_pos_of_neg A (negative bz B)
      rw [if_pos A,if_neg B,if_neg (noLt (Int.le_of_lt n)),timesNeg]
  · by_cases B : 0<b
    · have n := Int.mul_neg_of_neg_of_pos (negative az A) B
      rw [if_neg A,if_pos B,if_neg (noLt (Int.le_of_lt n)),timesComm (-u) v,timesNeg,timesComm v u]
    · have n := Int.mul_pos_of_neg_of_neg (negative az A) (negative bz B)
      rw [if_neg A,if_neg B,if_pos n,Int.neg_mul_neg]

/-- Signed source content is multiplicative, including zero and any
    overlap between the primitive factor families. -/
theorem signed_mul (p q : List Int) : signed (product p q)=signed p*signed q := by
  cases P : lastDegree p with
  | none =>
    have e := last_spec p
    rw [P] at e
    unfold signed
    rw [zero_left e q,P]
    exact (zeroTimes _).symm
  | some i =>
    cases Q : lastDegree q with
    | none =>
      have e := last_spec q
      rw [Q] at e
      unfold signed
      rw [zero_right p e,Q]
      exact (Int.mul_zero _).symm
    | some j =>
      have A := (last_exact p i).mp P
      have B := (last_exact q j).mp Q
      have D := FiniteFactorDegrees.product_degree A B
      have Z : coefficients (product p q) (i+j)=coefficients p i*coefficients q j := by
        rw [product_coeff]
        exact CoefficientPole.Degree.top_mul (A:=IntegerHost.rules)
          (p:=coefficients p) (q:=coefficients q) A.1 B.1
      unfold signed
      rw [P,Q,(last_exact _ _).mpr D,MasonGaussActual.content_mul]
      change (if 0<coefficients (product p q) (i+j) then (Int.ofNat (content p))*(Int.ofNat (content q))
          else -((Int.ofNat (content p))*(Int.ofNat (content q)))) =
        (if 0<coefficients p i then Int.ofNat (content p) else -(Int.ofNat (content p)))*
          (if 0<coefficients q j then Int.ofNat (content q) else -(Int.ofNat (content q)))
      rw [Z]
      exact sign_product A.2 B.2 _ _

theorem signed_both_negative :
    signed (product (IntegerRowArithmetic.scale (-2) [-1,0,1])
       (IntegerRowArithmetic.scale (-3) [0,1,1]))=6 := by rfl

#print axioms signed_mul
#print axioms signed_both_negative
end CoefficientPole.MasonSignedMultiplication
