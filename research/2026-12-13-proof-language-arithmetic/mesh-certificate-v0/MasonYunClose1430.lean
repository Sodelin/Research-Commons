import MasonDerivativeStrip1350
import MasonStockQuotientDegree
import MasonYunNoPowerTower1425
import MasonYunCongruence1425
import MasonYunObstruction1425
set_option autoImplicit false
namespace CoefficientPole.MasonYunClose
open StockPolynomialPacking (Divides)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale_eval product_eval eval_identifies)
open IntegerDegree (Degree)
open ListDegree (coefficients diffList lastDegree last_exact last_spec)
open PolynomialPowerWronskian (power)
open IntegerPseudoEuclid (combine Live)
open StockSquarefree (Squarefree)
open StockDerivativeStrip (next)

def firstQ (p : List Int) := (ActualStockGcd.derivativeCommon p).original.q

private def unit_dvd (G D : List Int) : Divides (power D 0) G :=
  ⟨1,by decide,G,by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval]
    change eval x G = (1+x*0)*eval x G
    rw [Int.mul_zero,Int.add_zero,Int.one_mul]⟩

def tower {D G : List Int}
    (step : ∀ n,Divides (power D n) G → Divides (power D (n+1)) G) :
    ∀ n,Divides (power D n) G
  | 0 => unit_dvd G D
  | n+1 => step n (tower step n)

/-- The bounded dynamical closure needs exactly one stock power-successor
    certificate. The input remains a raw row, with no factorization roster. -/
theorem squarefree_of_successor (p : List Int) (hp : Live p)
    (step : ∀ {D : List Int},
      Divides D (firstQ p) → Divides D (diffList (firstQ p)) →
      ∀ n,Divides (power D n) (next p) → Divides (power D (n+1)) (next p)) :
    Squarefree (firstQ p) := by
  let A := ActualStockGcd.derivativeCommon p
  let Q := firstQ p
  let G := next p
  let D := next Q
  let q := StockQuotientDegree.recover A.original hp
  have hQ : Live Q := ⟨q.quotient,q.quotientExact.2⟩
  have hG : Live G := IntegerPseudoEuclid.combine_live p (diffList p) (.inl hp)
  have hD : Live D := IntegerPseudoEuclid.combine_live Q (diffList Q) (.inl hQ)
  let R := ActualStockGcd.derivativeCommon Q
  have all := tower (step R.original R.derived)
  change lastDegree D=some 0
  cases dg : lastDegree G with
  | none =>
    obtain ⟨i,N⟩ := hG
    have z := last_spec G
    rw [dg] at z
    exact False.elim (N (z i))
  | some g =>
    cases dd : lastDegree D with
    | none =>
      obtain ⟨i,N⟩ := hD
      have z := last_spec D
      rw [dd] at z
      exact False.elim (N (z i))
    | some d =>
      cases d with
      | zero => rfl
      | succ i =>
        exact False.elim (MasonYunNoPowerTower.no_next_cut_power
          ((last_exact D _).mp dd) ((last_exact G _).mp dg) (all (g+1)))

def onePower {D G : List Int} (d : Divides D G) : Divides (power D 1) G :=
  ⟨d.stock,d.live,d.q,by
    apply eval_identifies
    intro x
    have e := FinitePolynomialPacking.eval_identical _ _ d.exact x
    rw [product_eval] at e
    rw [product_eval]
    change eval x (IntegerRowArithmetic.scale d.stock G) =
      eval x (IntegerRowArithmetic.product D [1]) * eval x d.q
    rw [product_eval]
    have unit : eval x [1]=1 := by
      change 1+x*0=1
      rw [Int.mul_zero,Int.add_zero]
    rw [unit]
    rw [PairArithmetic.timesComm (eval x D) 1,Int.one_mul]
    exact e⟩

def start {p D : List Int} (hp : Live p)
    (q : Divides D (firstQ p)) (qd : Divides D (diffList (firstQ p))) :
    Divides (power D 1) (next p) :=
  onePower (MasonYunCongruence.transfer hp q (MasonYunCongruence.extendLeft qd (next p)))

theorem squarefree_of_power_parts (p : List Int) (hp : Live p)
    (raise : ∀ {D : List Int}, ∀ n,
      Divides D (firstQ p) → Divides D (diffList (firstQ p)) →
      Divides (power D (n+1)) (next p) →
      Divides (power D (n+2)) (IntegerRowArithmetic.product (diffList (next p)) (firstQ p)))
    (close : ∀ {D : List Int}, ∀ k,
      StockPolynomialPacking.Bezout D (StockYunObstruction.Delta p) →
      Divides (power D k) (IntegerRowArithmetic.product (diffList (next p)) (firstQ p)) →
      Divides (power D k) (next p)) :
    Squarefree (firstQ p) := by
  apply squarefree_of_successor p hp
  intro D q qd k prev
  cases k with
  | zero => exact start hp q qd
  | succ n => exact close (n+2) (StockYunObstruction.residue_coprime hp q qd) (raise n q qd prev)

#print axioms tower
#print axioms squarefree_of_successor
#print axioms onePower
#print axioms start
#print axioms squarefree_of_power_parts
end CoefficientPole.MasonYunClose
