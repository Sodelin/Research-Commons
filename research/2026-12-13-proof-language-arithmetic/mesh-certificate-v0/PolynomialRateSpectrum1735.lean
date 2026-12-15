import PolynomialInverseOrder1735
set_option autoImplicit false
namespace PolynomialRateSpectrum
open ModulusZone (Value)
open PolynomialWidth (Term eval)
open NonnegativePolynomialChart (Inv Nonnegative)
open PolynomialInverseOrder (degree degree_checked)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic

def HasRate (f : Value→Value) (d : Nat) : Prop :=
  ∃ C : Int,0<C ∧ ∀ j : Int,0<j → Inv f j (C*j^d)

private theorem power_exp {j : Int} (h : 0<j) {a b : Nat} (t : a≤b) : j^a≤j^b := by
  induction t with
  | refl => exact refl _
  | @step n _ ih =>
    have q := scale (UnitPowerModulus.ipow_pos h n) (show 1≤j from h)
    rw [timesComm (j^n) 1,Int.one_mul,←Int.pow_succ] at q
    exact tri ih q

private theorem sep_mono {p q : Int} {a b : Value} (hp : 0<p) (h : p≤q) (s : Sep p a b) :
    Sep q a b :=
  tri s (rightScale ((gap _ _).mp (RelationalTail.pos hp s)) h)

/-- The finite computed least active degree is the exact threshold
    of uniformly admissible polynomial inverse-rank exponents. -/
theorem exact (C A : Value) (l : List Term) (a : 0≤A.v) (m : Nonnegative l)
    {e d : Nat} (hit : degree A l=some e) : HasRate (eval C A l) d ↔ e≤d := by
  obtain ⟨act,lb⟩ := degree_checked A l hit
  constructor
  · rintro ⟨B,p,K⟩
    by_cases h : e≤d
    · exact h
    obtain ⟨j,hj,h⟩ := PolynomialInverseOrder.no_lower C A l a m lb (Nat.lt_of_not_ge h) B (weak p)
    exact False.elim (SignedOrderCore.noLt (refl _) (h _ (mulPos p (UnitPowerModulus.ipow_pos hj d)) (K j hj)))
  · intro h
    obtain ⟨B,hB,K⟩ := PolynomialInverseOrder.upper C A l a m act
    refine ⟨B,hB,fun j hj x y a b s=>?_⟩
    have p := rightScale hB (power_exp hj h)
    rw [timesComm (j^d) B] at p
    exact sep_mono (mulPos (UnitPowerModulus.ipow_pos hj e) hB) p (K j hj x y a b s)
#print axioms exact
end PolynomialRateSpectrum

