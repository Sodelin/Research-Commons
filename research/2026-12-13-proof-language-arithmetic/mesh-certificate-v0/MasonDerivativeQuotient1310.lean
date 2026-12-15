import MasonDerivativeCommon1305
import MasonRationalLinearBezout
set_option autoImplicit false
namespace CoefficientPole.DerivativeQuotient
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Bezout Divides)
open ListDegree (coefficients)
open FinitePolynomialPacking (eval_identical)
open IntegerDegree (Degree)
open SignedOrderCore PairArithmetic

/-- Substitute finite exact stock-divisions into a source Bézout line. -/
def inheritBezout {ga gb a b : List Int} (A : Divides ga a)
    (B : Divides gb b) (h : Bezout a b) : Bezout ga gb where
  stock := A.stock * B.stock * h.stock
  live := IntegerVanishing.product_nonzero
    (IntegerVanishing.product_nonzero A.live B.live) h.live
  u := scale B.stock (product A.q h.u)
  v := scale A.stock (product B.q h.v)
  exact := by
    apply eval_identifies
    intro x
    have ha := eval_identical _ _ A.exact x
    have hb := eval_identical _ _ B.exact x
    have hh := eval_identical _ _ h.exact x
    rw [scale_eval,product_eval] at ha hb
    rw [plus_eval,product_eval,product_eval] at hh
    rw [plus_eval,product_eval,product_eval,scale_eval,scale_eval,product_eval,product_eval]
    have h1 : eval x ga * (B.stock * (eval x A.q * eval x h.u)) =
        (A.stock * B.stock) * (eval x a * eval x h.u) := by
      calc
        _ = (eval x ga * eval x A.q) * (B.stock * eval x h.u) := by ac_rfl
        _ = _ := by rw [← ha]; ac_rfl
    have h2 : eval x gb * (A.stock * (eval x B.q * eval x h.v)) =
        (A.stock * B.stock) * (eval x b * eval x h.v) := by
      calc
        _ = (eval x gb * eval x B.q) * (A.stock * eval x h.v) := by ac_rfl
        _ = _ := by rw [← hb]; ac_rfl
    have scalar (z : Int) : eval x [z] = z := by
      change z + x * 0 = z
      rw [Int.mul_zero, Int.add_zero]
    rw [h1,h2,← distribute,hh,scalar,scalar]

/-- Relabel the one source line for the other two pairs; no new input. -/
def sourceAC {a b c : List Int}
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (h : Bezout a b) : Bezout a c where
  stock := h.stock
  live := h.live
  u := PolynomialPowerWronskian.minusRow h.u h.v
  v := h.v
  exact := by
    apply eval_identifies
    intro x
    have he := eval_identical _ _ h.exact x
    have re : ∀ k, coefficients c k = coefficients (plus a b) k :=
      fun k => (rel k).trans (plus_coeff a b k).symm
    have ec := eval_identical _ _ re x
    rw [plus_eval] at ec
    rw [plus_eval,product_eval,product_eval] at he
    rw [plus_eval,product_eval,product_eval,PolynomialPowerWronskian.minusRow,
       plus_eval,scale_eval,ec,Int.mul_add,Int.add_mul,timesComm (-1),timesNeg,Int.mul_one,timesNeg]
    omega

def sourceBC {a b c : List Int}
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (h : Bezout a b) : Bezout b c :=
  sourceAC (fun k => (rel k).trans (comm _ _)) (RationalLinearBezout.swap h)

theorem degree_split {g p : List Int} (h : Divides g p) {d u v : Nat}
    (hd : Degree (coefficients p) d) (hu : Degree (coefficients g) u)
    (hv : Degree (coefficients h.q) v) : d = u+v := by
  have hp := (FiniteFactorDegrees.scale_degree h.stock h.live p d).mpr hd
  have hq := FinitePolynomialPacking.product_degree hu hv
  have H : Degree (coefficients (scale h.stock p)) (u+v) :=
    ⟨fun k hk => (h.exact k).trans (hq.1 k hk),
     fun e => hq.2 ((h.exact (u+v)).symm.trans e)⟩
  by_cases le : d ≤ u+v
  · by_cases eq : d = u+v
    · exact eq
    · exact False.elim (H.2 (hp.1 (u+v) (Nat.lt_of_le_of_ne le eq)))
  · exact False.elim (hp.2 (H.1 d (Nat.lt_of_not_ge le)))

theorem quotient_budget (a b c ga gb gc : List Int) {i j u v w ar br cr dc : Nat}
    (da : Degree (coefficients a) (i+1)) (db : Degree (coefficients b) (j+1))
    (dd : Degree (coefficients c) dc)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (sourceAB : Bezout a b)
    (A : DerivativeCommonFactors.Common ga a)
    (B : DerivativeCommonFactors.Common gb b)
    (C : DerivativeCommonFactors.Common gc c)
    (gA : Degree (coefficients ga) u) (gB : Degree (coefficients gb) v)
    (gC : Degree (coefficients gc) w)
    (qa : Degree (coefficients A.original.q) ar)
    (qb : Degree (coefficients B.original.q) br)
    (qc : Degree (coefficients C.original.q) cr) : dc < ar+br+cr := by
  have ab := inheritBezout A.original B.original sourceAB
  have ac := inheritBezout A.original C.original (sourceAC rel sourceAB)
  have bc := inheritBezout B.original C.original (sourceBC rel sourceAB)
  have bd := DerivativeCommonFactors.three_budget a b c ga gb gc da db rel sourceAB A B C
      ab (RationalLinearBezout.product_left ac bc) gA gB gC
  have aeq := degree_split A.original da gA qa
  have beq := degree_split B.original db gB qb
  have ceq := degree_split C.original dd gC qc
  omega
#print axioms inheritBezout
#print axioms sourceAC
#print axioms sourceBC
#print axioms degree_split
#print axioms quotient_budget
end CoefficientPole.DerivativeQuotient
