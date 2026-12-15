import MasonStockLcm1640
set_option autoImplicit false
namespace CoefficientPole.MasonStockLcm
open StockPolynomialPacking (Divides)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients lastDegree last_spec last_exact)
open IntegerRowArithmetic (scale_coeff product_coeff)
open IntegerVanishing (product_nonzero)
open IntegerHost (rules)

theorem zeroImage {p m : List Int} (P : ∀ k, coefficients p k = 0) (H : Divides p m) (k : Nat) :
    coefficients m k = 0 := by
  have V : Vanish rules (coefficients p) (k+1) := fun i _=>P i
  have A := (scale_coeff _ _ _).symm.trans ((H.exact k).trans
    ((product_coeff _ _ _).trans (zeroL V (coefficients H.q) k (Nat.lt_succ_self _))))
  cases e : coefficients m k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (product_nonzero H.live (by intro z; cases z) (e ▸ A))
  | negSucc n => exact False.elim (product_nonzero H.live (by intro z; cases z) (e ▸ A))

def zeroMultiple {p m : List Int} (M : ∀ k, coefficients m k = 0) : Divides p m :=
  ⟨1,by decide,[],fun k=>by
    rw [scale_coeff,Int.one_mul,M,product_coeff]
    exact (zeroR (show Vanish rules (coefficients ([] : List Int)) (k+1) from fun i _=>by cases i <;> rfl)
      (coefficients p) k (Nat.lt_succ_self _)).symm⟩

/-- The actual computed stocked LCM is total, including two zero sources.
The zero check is the same executable degree scan used by the compiler. -/
def computed_least_all {p q m : List Int} (L : Divides p m) (R : Divides q m) :
    Divides (computedRow p q) m := by
  cases e : lastDegree p with
  | some k => exact computed_least (.inl ⟨k,((last_exact _ _).mp e).2⟩) L R
  | none =>
    cases f : lastDegree q with
    | some j => exact computed_least (.inr ⟨j,((last_exact _ _).mp f).2⟩) L R
    | none =>
      have Z := last_spec p
      rw [e] at Z
      exact zeroMultiple (zeroImage Z L)

theorem computed_exact_all {p q m : List Int} :
    Nonempty (Divides (computedRow p q) m) ↔ Nonempty (Divides p m) ∧ Nonempty (Divides q m) :=
  ⟨fun ⟨D⟩=>⟨⟨StockEuclideanTransfer.trans (computed_left p q) D⟩,
    ⟨StockEuclideanTransfer.trans (computed_right p q) D⟩⟩,
    fun ⟨⟨L⟩,⟨R⟩⟩=>⟨computed_least_all L R⟩⟩

#print axioms zeroImage
#print axioms zeroMultiple
#print axioms computed_least_all
#print axioms computed_exact_all
end CoefficientPole.MasonStockLcm
