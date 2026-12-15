import HornerRecentering1130
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace RecenterSecantTransport1135
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open FiniteHornerDerivative (derivative)
open HornerRecentering1130 (step recenter step_eval exact_eval)
open EndpointMotion (add)
open RealLinear (mul)
open GaugeReplay (carryAdd)
open SignedOrderCore PairArithmetic

private theorem carry_mul {a b : Value} (r : Value) (e : Same a b) :
    Same (mul r a) (mul r b) := by
  dsimp only [Same,mul] at e ⊢
  have h := congrArg (fun x : Int=>r.v*r.d*x) e
  simp only [timesComm,slide,switch] at h ⊢
  exact h

private theorem zero_arith (x y : Value) :
    Same (add (atom 0) (mul x (atom 0))) (add (atom 0) (mul y (atom 0))) := by
  have z (v : Value) : Same (add (atom 0) (mul v (atom 0))) (atom 0) := by
    change (0*(v.d*1)+(v.v*0)*1)*1=0*(1*(v.d*1))
    rw [zeroTimes,Int.mul_zero v.v,zeroTimes,zeroTimes,Int.add_zero,zeroTimes]
  exact same_trans (z x) (z y).symm

private theorem regroup (a b c d e f : Int) :
    ((a+b)+c)+(d+(e+f))=(b+c)+((a+d)+(e+f)) := by
  calc
    _ = ((b+c)+a)+(d+(e+f)) := by rw [asc a b c,comm a (b+c)]
    _ = _ := by rw [asc (b+c) a,←asc a d (e+f)]

private theorem expansion (r x y t s w : Value) :
    Same (add (add (mul (add r x) t) s) (mul y (add t (mul (add r y) w))))
      (add (add (mul x t) s) (mul (add r y) (add t (mul y w)))) := by
  dsimp only [Same,add,mul,AdjacentSplice.plus]
  simp only [distribute,distributeLeft,slide,timesComm,switch]
  exact regroup _ _ _ _ _ _

theorem step_secant (r x y c : Value) (cs : List Value) :
    Same (secant x y (step r c cs)) (add (eval x cs) (mul (add r y) (secant x y cs))) := by
  induction cs generalizing c with
  | nil => exact zero_arith y (add r y)
  | cons s t ih =>
    exact same_trans (carryAdd (step_eval r x s t) (carry_mul y (ih s)))
      (expansion r x y (eval x t) s (secant x y t))

/-- Exact secant transport includes the diagonal, so the argument does
    not divide by the distance or invoke continuity to reach derivatives. -/
theorem transport (r x y : Value) (cs : List Value) :
    Same (secant x y (recenter r cs)) (secant (add r x) (add r y) cs) := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    exact same_trans (step_secant r x y c _)
      (carryAdd (exact_eval r x t) (carry_mul (add r y) ih))

theorem derivative_transport (r x : Value) (cs : List Value) :
    Same (eval x (derivative (recenter r cs))) (eval (add r x) (derivative cs)) :=
  same_trans (FiniteHornerDerivative.diagonal _ _).symm
    (same_trans (transport r x x cs) (FiniteHornerDerivative.diagonal _ _))

private theorem center_arg (r : Value) : Same (add r (atom 0)) r := by
  change (r.v*1+0*r.d)*r.d=r.v*(r.d*1)
  rw [zeroTimes,Int.add_zero,timesComm r.d 1,Int.one_mul,timesComm r.v 1,Int.one_mul]

theorem derivative_at_center (r : Value) (cs : List Value) :
    Same (eval (atom 0) (derivative (recenter r cs))) (eval r (derivative cs)) :=
  same_trans (derivative_transport r (atom 0) cs) (HornerRecentering1130.eval_respects (center_arg r) _)

theorem centered_simple_excludes_zero_derivative (r : Value) (cs : List Value)
    (e : FormalMultiplicityOrigin1125.ExactOrder 1 (recenter r cs)) :
    ¬FormalMultiplicityOrigin1125.Zero (eval r (derivative cs)) := by
  have f := FormalMultiplicityOrigin1125.survives _ 1 e
  exact fun z=>f (same_trans (derivative_at_center r cs) z)

#print axioms derivative_at_center
#print axioms centered_simple_excludes_zero_derivative
#print axioms expansion
#print axioms step_secant
#print axioms transport
#print axioms derivative_transport
end RecenterSecantTransport1135
