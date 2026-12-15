import MasonSharpPullback1725
set_option autoImplicit false
namespace CoefficientPole.MasonSharpLinearPullback
open ListDegree (coefficients last_exact diffList diff_coeff)
open IntegerDegree (Degree)
open IntegerRowArithmetic (scale plus product scale_eval plus_eval product_eval scale_coeff plus_coeff eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open MasonSharpPullback (shift A B C)
open PairArithmetic SignedOrderCore
open StockPolynomialPacking (Bezout)
open IntegerVanishing (product_nonzero)
open MasonSparseSupportCheck (Report compute support)

abbrev L (a b : Int) : List Int := [b,a]
abbrev F (a b : Int) (n : Nat) := power (L a b) (n+1)

private theorem scalar (x s : Int) : eval x [s]=s := by
  change s+x*0=s
  rw [Int.mul_zero,Int.add_zero]

private theorem linearDegree {a : Int} (h : a≠0) (b : Int) : Degree (coefficients (L a b)) 1 :=
  ⟨fun k z=>by cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ z)
    | succ k => cases k with
      | zero => exact False.elim (Nat.lt_irrefl _ z)
      | succ k => rfl,
    h⟩

def linearBezout {a : Int} (h : a≠0) (b : Int) : Bezout (L a b) (diffList (L a b)) :=
  ⟨a,h,[],[1],by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval]
    change eval x (L a b)*0+eval x [1*a]*eval x [1]=eval x [a]
    rw [scalar,scalar,scalar,Int.one_mul,Int.mul_zero,Int.zero_add,timesComm a 1,Int.one_mul]⟩

private theorem diffShift (n : Nat) (a b t x : Int) :
    eval x (diffList (shift (F a b n) t))=t*eval x (diffList (F a b n)) := by
  rw [←scale_eval]
  apply FinitePolynomialPacking.eval_identical
  intro k
  rw [scale_coeff,diff_coeff,diff_coeff]
  change Int.ofNat (k+1)*coefficients (shift (F a b n) t) (k+1)=
    t*(Int.ofNat (k+1)*coefficients (F a b n) (k+1))
  rw [plus_coeff]
  change Int.ofNat (k+1)*(coefficients (scale t (F a b n)) (k+1)+0)=_
  rw [Int.add_zero,scale_coeff,switch]

private theorem negOne (x : Int) : (-1)*x= -x := by
  rw [timesComm (-1),timesNeg,timesComm x 1,Int.one_mul]

def shiftedBezout (n : Nat) {a : Int} (h : a≠0) (b t : Int) :
    Bezout (shift (F a b n) t) (diffList (shift (F a b n) t)) := by
  let s := Int.ofNat (n+1)*a
  have nz : s≠0 := product_nonzero (fun E=>Nat.noConfusion (Int.ofNat.inj E)) h
  refine ⟨-s,fun z=>nz (Int.neg_eq_zero.mp z),[s],scale (-1) (L a b),?_⟩
  apply eval_identifies
  intro x
  rw [plus_eval,product_eval,product_eval,scalar x s,scalar x (-s),scale_eval,negOne,diffShift,
    StockSquarefreePower.derivative_eval,plus_eval,scale_eval,scalar x (-1)]
  change (t*eval x (F a b n)+(-1))*s +
    (t*(eval x (power (L a b) n)*(Int.ofNat (n+1)*eval x [1*a])))*(-eval x (L a b))=-s
  rw [scalar,Int.one_mul]
  change (t*eval x (product (L a b) (power (L a b) n))+(-1))*s +
    (t*(eval x (power (L a b) n)*s))*(-eval x (L a b))=-s
  rw [product_eval,distributeLeft,negOne,timesNeg]
  let u := eval x (L a b)
  let v := eval x (power (L a b) n)
  have E : t*(u*v)*s=(t*(v*s))*u := by
    rw [slide t (u*v),slide t (v*s),slide u v,timesComm u (v*s)]
  rw [E,comm ((t*(v*s))*u),asc,inverse,Int.add_zero]

private theorem shiftLive {p : List Int} {n : Nat} (D : Degree (coefficients p) (n+1)) :
    IntegerPseudoEuclid.Live (shift p 1) := by
  refine ⟨n+1,?_⟩
  rw [plus_coeff,scale_coeff]
  change 1*coefficients p (n+1)+0≠0
  rw [Int.one_mul,Int.add_zero]
  exact D.2

theorem sharp (n : Nat) {a : Int} (h : a≠0) (b : Int) :
    ∃ O : Report (A (F a b n)) (B (F a b n)) (C (F a b n)),
      compute (A (F a b n)) (B (F a b n)) (C (F a b n))=some O ∧
      O.proof.original.da.source=2*(n+1) ∧ O.proof.original.db.source=2*(n+1) ∧
      O.proof.original.dc.source=n+1 ∧ support O=2*(n+1)+1 := by
  have D := FiniteFactorDegrees.power_degree (L a b) 1 (n+1) (linearDegree h b)
  rw [Nat.one_mul] at D
  obtain ⟨O,E,P,Q,R⟩ := MasonSharpPullback.accept (F a b n) D
  let U := MasonCompactDomain.verified ⟨n+1,D.2⟩
  let G := StockQuotientDegree.derivativeDegrees (F a b n) ⟨n+1,D.2⟩
  let V := MasonCompactDomain.verified (shiftLive D)
  have W : MasonSparseRadicalRead.weight U.1.entries=1 := by
    rw [←MasonSparseRadicalRead.exactDegree U.2 G]
    exact Option.some.inj (((last_exact _ _).mpr G.quotientExact).symm.trans
      (StockSquarefreePower.gcd_and_residual (L a b) (linearDegree h b) (linearBezout h b) n).2)
  exact ⟨O,E,P,Q,R,(MasonSharpPullback.sharp_iff_base D O
    (StockSquarefree.clean_guard (shiftedBezout n h b 1))
    (StockSquarefree.clean_guard (shiftedBezout n h b 2)) U.2 V.2).mpr W⟩

#print axioms linearBezout
#print axioms shiftedBezout
#print axioms sharp
end CoefficientPole.MasonSharpLinearPullback
