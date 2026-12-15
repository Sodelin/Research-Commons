import MasonStockLcm1640
import MasonCanonicalGcd1640
set_option autoImplicit false
namespace CoefficientPole.MasonCanonicalLcm
open MasonCanonicalGcd
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Divides)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open MasonStripScale (Rel flip)
open MasonActualLayers (moveDivisor)

private def exactly {g p a : List Int} (H : ∀ x,eval x p=eval x g*eval x a) : Divides g p :=
  ⟨1,by decide,a,by
    apply eval_identifies
    intro x
    rw [product_eval,scale_eval,Int.one_mul,H]⟩

/-- The aligned join is least with respect to completely external
    common multiples, not just comparison among the aligned labels. -/
def least_from_shares {G J p q m : List Int} {i : Nat} (S : Shares G J p q)
    (D : Degree (coefficients G) i) (P : Divides p m) (Q : Divides q m) : Divides J m := by
  let A := exactly S.left
  let B := exactly S.right
  let h := MasonStockLcm.least D A B S.coprime P Q
  let e : Rel J (MasonStockLcm.row A B) :=
    MasonCompactRecode.coefficientsAlias (eval_identifies _ _ (fun x=>
      (S.join x).trans (by rw [product_eval,product_eval]; rfl)) )
  exact moveDivisor (flip e) h

#print axioms least_from_shares
end CoefficientPole.MasonCanonicalLcm
