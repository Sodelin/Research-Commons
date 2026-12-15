import MasonGaussActual1510
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralBoundary
open StockPolynomialContent (content content_live content_dvd)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients)
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open MasonGaussClose (content_alias signed_content)
open FinitePolynomialPacking (eval_identical)
open PairArithmetic SignedOrderCore

abbrev Integral := FinitePolynomialPacking.Divides
abbrev Stocked := StockPolynomialPacking.Divides

def quotient (s : Int) : List Int → List Int
  | [] => []
  | a::as => (a/s)::quotient s as

private theorem quotient_coeff (s : Int) (p : List Int) (k : Nat) :
    coefficients (quotient s p) k=coefficients p k/s := by
  induction p generalizing k with
  | nil => exact (Int.zero_ediv s).symm
  | cons p q ih =>
    cases k with
    | zero => rfl
    | succ n => exact ih n

theorem quotient_stock_divides {p q : List Int} (D : Stocked p q) (P : Live p)
    (C : content p∣content q) : D.stock.natAbs∣content D.q := by
  obtain ⟨k,e⟩ := C
  have h := content_alias D.exact
  rw [signed_content,MasonGaussActual.content_mul,e] at h
  have E : content p*(D.stock.natAbs*k)=content p*content D.q := by
    calc
      _ = D.stock.natAbs*(content p*k) := by
        rw [←Nat.mul_assoc,Nat.mul_comm (content p) D.stock.natAbs,Nat.mul_assoc]
      _ = _ := h
  exact ⟨k,(Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (content_live P)) E).symm⟩

private theorem cancel {s a b : Int} (H : s≠0) (h : s*a=s*b) : a=b := by
  have e : (a-b)*s=0 := by
    rw [subTimes,timesComm a s,timesComm b s,h,diag]
  have z := (IntegerVanishing.nonzero_factor H).mp e
  have ee := congrArg (·+b) z
  change (a-b)+b=0+b at ee
  rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm 0,Int.add_zero] at ee
  exact ee

/-- A stocked quotient becomes an exact integer quotient precisely
    when its source content can be removed. The coefficient divisions
    by the computed stock are all exact, even for a negative stock. -/
def removeStock {p q : List Int} (D : Stocked p q) (P : Live p)
    (H : content p∣content q) : Integral p q := by
  refine ⟨quotient D.stock D.q,?_⟩
  have C := quotient_stock_divides D P H
  have clear k : coefficients (scale D.stock (quotient D.stock D.q)) k=coefficients D.q k := by
    have w := Nat.dvd_trans C (content_dvd D.q k)
    have d : (Int.ofNat D.stock.natAbs) ∣ coefficients D.q k :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr w)
    have r : D.stock ∣ coefficients D.q k := Int.natAbs_dvd.mp d
    rw [scale_coeff,quotient_coeff,Int.mul_ediv_cancel_of_dvd r]
  apply eval_identifies
  intro x
  have L := eval_identical _ _ D.exact x
  have R := eval_identical _ _ clear x
  rw [scale_eval,product_eval] at L
  rw [scale_eval] at R
  apply cancel D.live
  rw [product_eval,L,←R,switch (eval x p) D.stock]

theorem integral_iff {p q : List Int} (P : Live p) :
    Nonempty (Integral p q) ↔ Nonempty (Stocked p q) ∧ content p∣content q := by
  constructor
  · intro ⟨D⟩
    exact ⟨⟨StockPolynomialPacking.lift D⟩,⟨content D.q,
      (content_alias D.exact).trans (MasonGaussActual.content_mul p D.q)⟩⟩
  · intro ⟨⟨D⟩,H⟩
    exact ⟨removeStock D P H⟩

private def witness : Stocked [2,2] [1,1] :=
  ⟨2,by decide,[1],fun k=>by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => rfl⟩

theorem primitive_fixture :
    Nonempty (Stocked [2,2] [1,1]) ∧ ¬Nonempty (Integral [2,2] [1,1]) := by
  refine ⟨⟨witness⟩,?_⟩
  intro E
  have F := ((integral_iff (p:=[2,2]) (q:=[1,1]) ⟨0,by decide⟩).mp E).2
  change 2∣1 at F
  exact (by decide : ¬(2∣1 : Prop)) F

#print axioms quotient_stock_divides
#print axioms removeStock
#print axioms integral_iff
#print axioms primitive_fixture
end CoefficientPole.MasonIntegralBoundary

