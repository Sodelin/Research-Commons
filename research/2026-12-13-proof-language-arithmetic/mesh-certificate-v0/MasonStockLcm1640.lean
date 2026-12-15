import MasonComputedCofactors1420
import MasonTraceDivisibility1630
set_option autoImplicit false
namespace CoefficientPole.MasonStockLcm
open IntegerSynthetic (eval)
open StockPolynomialPacking (Divides Bezout)
open IntegerRowArithmetic
open IntegerPseudoEuclid (Live combine)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open FinitePolynomialPacking (eval_identical)
open MasonStripScale (Rel flip)
open MasonActualLayers (moveDivisor)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)

def factorRel {g p : List Int} (D : Divides g p) : Rel p (product g D.q) :=
  ⟨D.stock,1,D.live,by decide,fun k=>(scale_coeff _ _ _).symm.trans
    ((D.exact k).trans (Int.one_mul _).symm)⟩

/-- Once the same nonzero factor is present in two exact stocked
    relations, the quotient-level divisibility is purely cancellative. -/
def cancel_common {g a m : List Int} {i : Nat} (G : Degree (coefficients g) i)
    (M : Divides g m) (D : Divides (product g a) m) : Divides a M.q := by
  refine ⟨D.stock,D.live,scale M.stock D.q,?_⟩
  apply StockScalarProportionality.cancel_product G
  intro x
  have H := eval_identical _ _ M.exact x
  have K := eval_identical _ _ D.exact x
  rw [scale_eval,product_eval] at H
  rw [scale_eval,product_eval,product_eval,slide] at K
  rw [scale_eval,product_eval,scale_eval,switch (eval x g) D.stock,←H,
    switch D.stock M.stock,K,switch M.stock (eval x g),switch M.stock (eval x a)]

def reattach {g a m : List Int} (M : Divides g m) (D : Divides a M.q) :
    Divides (product g a) m := by
  refine ⟨D.stock*M.stock,product_nonzero D.live M.live,D.q,?_⟩
  apply eval_identifies
  intro x
  have H := eval_identical _ _ M.exact x
  have K := eval_identical _ _ D.exact x
  rw [scale_eval,product_eval] at H K
  rw [scale_eval,product_eval,product_eval,slide D.stock,H,switch D.stock (eval x g),K,slide]

abbrev row {g p q : List Int} (A : Divides g p) (B : Divides g q) : List Int :=
  product g (product A.q B.q)

private def factorLeft {g a b : List Int} : Divides (product g a) (product g (product a b)) :=
  ⟨1,by decide,b,by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval,product_eval,product_eval,product_eval,slide]⟩

private def factorRight {g a b : List Int} : Divides (product g b) (product g (product a b)) :=
  ⟨1,by decide,a,by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval,product_eval,product_eval,product_eval,
      slide,timesComm (eval x a) (eval x b)]⟩

def upper_left {g p q : List Int} (A : Divides g p) (B : Divides g q) : Divides p (row A B) :=
  moveDivisor (flip (factorRel A)) (factorLeft (b:=B.q))

def upper_right {g p q : List Int} (A : Divides g p) (B : Divides g q) : Divides q (row A B) :=
  moveDivisor (flip (factorRel B)) (factorRight (a:=A.q))

/-- Least common multiple in the stocked divisibility preorder.
    This works for ANY external multiple, not only a row expressed in
    a shared roster and not only the output of a normalization algorithm. -/
def least {g p q m : List Int} {i : Nat} (G : Degree (coefficients g) i)
    (A : Divides g p) (B : Divides g q) (coprime : Bezout A.q B.q)
    (L : Divides p m) (R : Divides q m) : Divides (row A B) m := by
  let M := StockEuclideanTransfer.trans A L
  let a := cancel_common G M (moveDivisor (factorRel A) L)
  let b := cancel_common G M (moveDivisor (factorRel B) R)
  exact reattach M (StockPolynomialPacking.packPair coprime a b)

def computedRow (p q : List Int) : List Int :=
  row (ActualStockGcd.common_receipts p q).1 (ActualStockGcd.common_receipts p q).2

def computed_left (p q : List Int) : Divides p (computedRow p q) :=
  upper_left _ _

def computed_right (p q : List Int) : Divides q (computedRow p q) :=
  upper_right _ _

def computed_least {p q m : List Int} (H : Live p ∨ Live q)
    (L : Divides p m) (R : Divides q m) : Divides (computedRow p q) m := by
  let G := MasonRosterDegrees.degreeScan (combine p q).row (IntegerPseudoEuclid.combine_live p q H)
  exact least G.2 _ _ (StockComputedCofactors.cofactors p q H) L R

theorem computed_exact {p q m : List Int} (H : Live p ∨ Live q) :
    Nonempty (Divides (computedRow p q) m) ↔ Nonempty (Divides p m) ∧ Nonempty (Divides q m) :=
  ⟨fun ⟨D⟩=>⟨⟨StockEuclideanTransfer.trans (computed_left p q) D⟩,
    ⟨StockEuclideanTransfer.trans (computed_right p q) D⟩⟩,
    fun ⟨⟨L⟩,⟨R⟩⟩=>⟨computed_least H L R⟩⟩

#print axioms cancel_common
#print axioms reattach
#print axioms least
#print axioms computed_least
#print axioms computed_exact
end CoefficientPole.MasonStockLcm
