import MasonGuardEval1905
import PolynomialIntegralLinearity
import CubicTiltFTC
import GaugeRecode
set_option autoImplicit false
namespace CoefficientPole.MasonGuardRational
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open MovingWindow (atom)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
open IntegerRowArithmetic (plus scale product scale_coeff)
open ListDegree (coefficients)
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv)

def E (x : Value) (p : List Int) : Value := FiniteHornerModulus.eval x (p.map atom)

private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  simp [Same,add,AdjacentSplice.plus,atom]

private theorem zeroMul (x : Value) : Same (RealLinear.mul x (atom 0)) (atom 0) := by
  simp [Same,RealLinear.mul,atom]

private theorem atomAdd (a b : Int) : Same (atom (a+b)) (add (atom a) (atom b)) := by
  simp [Same,add,AdjacentSplice.plus,atom]

private theorem atomMul (a b : Int) : Same (atom (a*b)) (RealLinear.mul (atom a) (atom b)) := by
  simp [Same,RealLinear.mul,atom]

private theorem commM (a b : Value) : Same (RealLinear.mul a b) (RealLinear.mul b a) := by
  simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem assocM (a b c : Value) : Same (RealLinear.mul (RealLinear.mul a b) c) (RealLinear.mul a (RealLinear.mul b c)) := by
  simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem dist (a b c : Value) : Same (RealLinear.mul a (add b c)) (add (RealLinear.mul a b) (RealLinear.mul a c)) := by
  simp [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem leftDist (a b c : Value) : Same (RealLinear.mul (add a b) c) (add (RealLinear.mul a c) (RealLinear.mul b c)) :=
  same_trans (commM _ _) (same_trans (dist _ _ _) (carryAdd (commM _ _) (commM _ _)))

private theorem tailZero (x : Value) : Same (E x []) (add (RealLinear.mul x (E x [])) (atom 0)) :=
  (same_trans (carryAdd (zeroMul x) rfl) (neutral _)).symm

theorem coeffEval (x : Value) (p q : List Int) (H : ∀ k, coefficients p k = coefficients q k) :
    Same (E x p) (E x q) := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b q ih =>
      have e : b = 0 := (H 0).symm
      subst b
      exact same_trans (tailZero x) (carryAdd (prod rfl (ih (fun k=>H (k+1)))) rfl)
  | cons a p ih =>
    cases q with
    | nil =>
      have e : a = 0 := H 0
      subst a
      exact same_trans (carryAdd (prod rfl (ih [] (fun k=>H (k+1)))) rfl) (tailZero x).symm
    | cons b q =>
      have e : a = b := H 0
      subst b
      exact carryAdd (prod rfl (ih q (fun k=>H (k+1)))) rfl

private theorem mergeMap (p q : List Int) :
    ∀ x, Same (E x (plus p q))
      (FiniteHornerModulus.eval x (PolynomialIntegralLinearity.merge (p.map atom) (q.map atom))) := by
  induction p generalizing q with
  | nil => intro x; cases q <;> rfl
  | cons a p ih =>
    cases q with
    | nil => intro x; rfl
    | cons b q => intro x; exact carryAdd (prod rfl (ih q x)) (atomAdd a b)

theorem plusE (x : Value) (p q : List Int) :
    Same (E x (plus p q)) (add (E x p) (E x q)) :=
  same_trans (mergeMap p q x) (PolynomialIntegralLinearity.eval_add x (p.map atom) (q.map atom))

theorem scaleE (x : Value) (c : Int) (p : List Int) :
    Same (E x (scale c p)) (RealLinear.mul (atom c) (E x p)) := by
  induction p with
  | nil => exact (zeroMul _).symm
  | cons a p ih =>
    change Same (add (RealLinear.mul x (E x (scale c p))) (atom (c*a))) (RealLinear.mul (atom c) (add (RealLinear.mul x (E x p)) (atom a)))
    have Z : Same (RealLinear.mul x (RealLinear.mul (atom c) (E x p))) (RealLinear.mul (atom c) (RealLinear.mul x (E x p))) := by
      simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    exact same_trans (carryAdd (same_trans (prod rfl ih) Z) (atomMul _ _)) (dist _ _ _).symm

theorem productE (x : Value) (p q : List Int) :
    Same (E x (product p q)) (RealLinear.mul (E x p) (E x q)) := by
  induction p with
  | nil => exact same_trans (zeroMul _).symm (commM _ _)
  | cons a p ih =>
    refine same_trans (plusE x (scale a q) (0::product p q)) ?_
    refine same_trans (carryAdd (scaleE x a q) (same_trans (neutral _) (prod rfl ih))) ?_
    refine same_trans (carryAdd rfl (assocM _ _ _).symm) ?_
    rw [Spike.Stack.symV]
    exact (leftDist _ _ _).symm

def read (p : Row) (x : Value) : Value :=
  RealLinear.mul ⟨p.den,p.den*p.den,(MasonGuardEval.intRead p 0).pos⟩ (E x p.num)

theorem literal {p q : Row} (D : QDiv p q) (x : Value) :
    Same (read q x) (RealLinear.mul (read p x) (read D.quotient x)) := by
  let h := D.quotient
  have C : ∀ k,coefficients (scale (p.den*h.den) q.num) k =
      coefficients (scale q.den (product p.num h.num)) k :=
    fun k=>(scale_coeff _ _ _).trans ((D.exact k).trans (scale_coeff _ _ _).symm)
  have L := scaleE x (p.den*h.den) q.num
  have R := same_trans (scaleE x q.den (product p.num h.num)) (prod rfl (productE x p.num h.num))
  have A := same_trans L.symm (same_trans (coeffEval x _ _ C) R)
  have T : (p.den*h.den)*(E x q.num).v*((E x p.num).d*(E x h.num).d) =
      q.den*((E x p.num).v*(E x h.num).v)*(E x q.num).d := by
    simpa [Same,RealLinear.mul,atom,Int.one_mul] using A
  change (q.den*(E x q.num).v)*((p.den*p.den*(E x p.num).d)*(h.den*h.den*(E x h.num).d)) =
    ((p.den*(E x p.num).v)*(h.den*(E x h.num).v))*(q.den*q.den*(E x q.num).d)
  calc
    _ = (p.den*h.den*q.den) * ((p.den*h.den)*(E x q.num).v*((E x p.num).d*(E x h.num).d)) := by ac_rfl
    _ = (p.den*h.den*q.den) * (q.den*((E x p.num).v*(E x h.num).v)*(E x q.num).d) := congrArg (fun z=>(p.den*h.den*q.den)*z) T
    _ = _ := by ac_rfl

#print axioms literal
end CoefficientPole.MasonGuardRational
