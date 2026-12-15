import MasonGaussSigned1510
import MasonGaussModulus1510
import MasonGaussFirst1510
set_option autoImplicit false
namespace CoefficientPole.MasonGaussActual
open StockPolynomialContent (content primitive exact_scale primitive_one)
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients)
open SignedOrderCore PairArithmetic
open MasonRawMultiplicityBasis (Basis)
open MasonGaussClose (Atom AtomCompiler ActiveCompiler content_alias signed_content)

def atomCompiler : AtomCompiler := fun n h =>
  let P := StockGaussModulus.least n h
  ⟨P.d,P.above,P.divides,StockGaussModulus.zeroProduct P⟩

def activeCompiler : ActiveCompiler := fun m h p c =>
  let P := MasonGaussFirst.primitive (Int.ofNat m) (Int.ofNat_lt.mpr h) (p:=p) c
  ⟨P.index,fun j b=>⟨(P.before j b).1,(P.before j b).2⟩,P.active⟩

theorem primitive_product {p q : List Int} (P : content p=1) (Q : content q=1) :
    content (product p q)=1 :=
  MasonGaussClose.gauss atomCompiler activeCompiler P Q

private theorem grid (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [slide a,slide a,switch b c d]

theorem content_mul_live {p q : List Int} (P : Live p) (Q : Live q) :
    content (product p q)=content p*content q := by
  have e : ∀ k,coefficients (scale (Int.ofNat (content p*content q))
        (product (primitive p) (primitive q))) k=coefficients (product p q) k := by
    apply eval_identifies
    intro x
    have a := FinitePolynomialPacking.eval_identical _ _ (exact_scale p) x
    have b := FinitePolynomialPacking.eval_identical _ _ (exact_scale q) x
    rw [scale_eval] at a b
    rw [scale_eval,product_eval,product_eval]
    change ((Int.ofNat (content p))*(Int.ofNat (content q)))*
        (eval x (primitive p)*eval x (primitive q))=_
    rw [grid,a,b]
  have h := content_alias e
  rw [signed_content,primitive_product (primitive_one P) (primitive_one Q),Nat.mul_one] at h
  exact h.symm

private theorem zero_left {p : List Int} (h : ∀ k,coefficients p k=0) (q : List Int) :
    content (product p q)=0 := by
  have e : ∀ k,coefficients (product p q) k=coefficients [] k := by
    apply eval_identifies
    intro x
    have z := FinitePolynomialPacking.eval_identical p [] h x
    change eval x p=0 at z
    rw [product_eval,z,Int.zero_mul]
    rfl
  exact content_alias e

private theorem zero_right (p : List Int) {q : List Int} (h : ∀ k,coefficients q k=0) :
    content (product p q)=0 := by
  have e : ∀ k,coefficients (product p q) k=coefficients (product q p) k := by
    apply eval_identifies
    intro x
    rw [product_eval,product_eval,Int.mul_comm]
  exact (content_alias e).trans (zero_left h p)

theorem content_mul (p q : List Int) : content (product p q)=content p*content q := by
  cases hp : ListDegree.lastDegree p with
  | none =>
    have P := ListDegree.last_spec p
    rw [hp] at P
    have h := content_alias (q:=[]) P
    change content p=0 at h
    rw [zero_left P q,h,Nat.zero_mul]
  | some i =>
    cases hq : ListDegree.lastDegree q with
    | none =>
      have Q := ListDegree.last_spec q
      rw [hq] at Q
      have h := content_alias (q:=[]) Q
      change content q=0 at h
      rw [zero_right p Q,h,Nat.mul_zero]
    | some j => exact content_mul_live ⟨i,((ListDegree.last_exact _ _).mp hp).2⟩ ⟨j,((ListDegree.last_exact _ _).mp hq).2⟩

theorem normalized_signed_content {p : List Int} {B : Basis p}
    (e : MasonNormalizedBasis.compute p=some B) :
    B.l=1 ∧ B.r.natAbs=content p ∧
      ∃ n, IntegerDegree.Degree (coefficients p) n ∧ (0<B.r ↔ 0<coefficients p n) :=
  MasonGaussSigned.actual atomCompiler activeCompiler e

#print axioms atomCompiler
#print axioms activeCompiler
#print axioms primitive_product
#print axioms content_mul_live
#print axioms content_mul
#print axioms normalized_signed_content
end CoefficientPole.MasonGaussActual
