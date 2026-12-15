import MasonRationalLatticeAbsorption1840
set_option autoImplicit false
namespace CoefficientPole.MasonRationalCommonFactor
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv fromStocked toStocked)
open MasonTotalRationalLcm (zeroRow trans)
open MasonRationalLatticeAbsorption (G L Same Normal norm normSame normalized_unique join_normal)
open IntegerRowArithmetic (product product_eval scale scale_eval eval_identifies)
open IntegerSynthetic (eval)
open IntegerVanishing (product_nonzero)
open StockPolynomialPacking (Divides)
open FinitePolynomialPacking (eval_identical)
open PairArithmetic SignedOrderCore
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients lastDegree last_exact last_spec)
open MasonStripScale (flip move)
open MasonActualLayers (moveDivisor)

def times (h p : Row) : Row :=
  ⟨product h.num p.num,h.den*p.den,product_nonzero h.live p.live⟩

private def factorStock (h p : Row) : Divides h.num (times h p).num :=
  ⟨1,by decide,p.num,fun k=>by rw [IntegerRowArithmetic.scale_coeff,Int.one_mul]; rfl⟩

def factor (h p : Row) : QDiv h (times h p) := fromStocked (factorStock h p)

def mulD {p q : Row} (h : Row) (D : QDiv p q) : QDiv (times h p) (times h q) := by
  let T := toStocked D
  apply fromStocked
  refine ⟨T.stock,T.live,T.q,?_⟩
  apply eval_identifies
  intro x
  have E := eval_identical _ _ T.exact x
  rw [scale_eval,product_eval] at E
  change eval x (scale T.stock (product h.num q.num)) = eval x (product (product h.num p.num) T.q)
  rw [scale_eval,product_eval,product_eval,product_eval,switch T.stock, E,slide]

private def cofactor {h m : Row} (M : QDiv h m) : Row := ⟨(toStocked M).q,1,by decide⟩

private def cancel {h p m : Row} (H : Live h.num) (M : QDiv h m) (D : QDiv (times h p) m) :
    QDiv p (cofactor M) := by
  let V := MasonRosterDegrees.degreeScan h.num H
  exact fromStocked (MasonStockLcm.cancel_common V.2 (toStocked M) (toStocked D))

private def reattach {h p m : Row} (M : QDiv h m) (D : QDiv p (cofactor M)) :
    QDiv (times h p) m :=
  fromStocked (MasonStockLcm.reattach (toStocked M) (toStocked D))

def join_live (h p q : Row) (H : Live h.num) :
    Same (L (times h p) (times h q)).row (times h (L p q).row) := by
  let A := L (times h p) (times h q)
  let B := L p q
  let M := trans (factor h p) A.left
  exact ⟨A.least (mulD h B.left) (mulD h B.right),
    reattach M (B.least (cancel H M A.left) (cancel H M A.right))⟩

private def lowerCofactor {h m p : Row} (H : Live h.num) (M : QDiv h m)
    (D : QDiv m (times h p)) : QDiv (cofactor M) p := by
  let V := MasonRosterDegrees.degreeScan h.num H
  exact fromStocked (MasonStockLcm.cancel_common V.2 (factorStock h p)
    (moveDivisor (MasonStockLcm.factorRel (toStocked M)) (toStocked D)))

def meet_live (h p q : Row) (H : Live h.num) :
    Same (G (times h p) (times h q)).row (times h (G p q).row) := by
  let A := G (times h p) (times h q)
  let B := G p q
  let M := A.greatest (factor h p) (factor h q)
  let D := B.greatest (lowerCofactor H M A.left) (lowerCofactor H M A.right)
  exact ⟨fromStocked (moveDivisor (flip (MasonStockLcm.factorRel (toStocked M)))
      (toStocked (mulD h D))),
    A.greatest (mulD h B.left) (mulD h B.right)⟩

private theorem product_zero (h p : Row) (H : ∀ k,coefficients h.num k=0) :
    ∀ k,coefficients (times h p).num k=0 := by
  have E := eval_identifies (times h p).num [] (fun x=>by
    change eval x (product h.num p.num)=eval x []
    rw [product_eval,eval_identical h.num [] (fun k=>H k)]
    change 0*eval x p.num=0
    exact Int.zero_mul _)
  exact E

private def zeros {p q : Row} (A : ∀ k, coefficients p.num k=0)
    (B : ∀ k,coefficients q.num k=0) : Same p q :=
  ⟨fromStocked (MasonStockLcm.zeroMultiple B),fromStocked (MasonStockLcm.zeroMultiple A)⟩

theorem scaled (h p q : Row) :
    Nonempty (Same (G (times h p) (times h q)).row (times h (G p q).row)) ∧
    Nonempty (Same (L (times h p) (times h q)).row (times h (L p q).row)) := by
  cases D : lastDegree h.num with
  | some k =>
    have H : Live h.num := ⟨k,((last_exact _ _).mp D).2⟩
    exact ⟨⟨meet_live h p q H⟩,⟨join_live h p q H⟩⟩
  | none =>
    have H : ∀ k, coefficients h.num k=0 := by
      have F := last_spec h.num
      rw [D] at F
      exact F
    let A := G (times h p) (times h q)
    let B := L (times h p) (times h q)
    exact ⟨⟨zeros (MasonStockLcm.zeroImage (fun _=>rfl)
      (toStocked (A.greatest (d:=zeroRow) (fromStocked (MasonStockLcm.zeroMultiple (product_zero h p H)))
        (fromStocked (MasonStockLcm.zeroMultiple (product_zero h q H))))))
      (product_zero h (G p q).row H)⟩,
      ⟨zeros (MasonStockLcm.zeroImage (product_zero h p H) (toStocked B.left))
      (product_zero h (L p q).row H)⟩⟩

theorem normalized (h p q : Row) :
    MasonGeneralRationalAlias.RowSame (G (times h p) (times h q)).row (norm (times h (G p q).row)) ∧
    MasonGeneralRationalAlias.RowSame (L (times h p) (times h q)).row (norm (times h (L p q).row)) := by
  obtain ⟨⟨A⟩,⟨B⟩⟩ := scaled h p q
  exact ⟨normalized_unique (MasonRationalGcdFold.monicOrZero ..)
      (MasonRationalGcdFold.monicOrZero ..) (A.chain (normSame _)),
    normalized_unique (join_normal ..)
      (MasonRationalGcdFold.monicOrZero ..) (B.chain (normSame _))⟩

#print axioms scaled
#print axioms normalized
#print axioms meet_live
#print axioms join_live
end CoefficientPole.MasonRationalCommonFactor
