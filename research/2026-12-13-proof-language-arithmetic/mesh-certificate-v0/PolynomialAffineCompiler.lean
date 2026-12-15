import DirectedPolynomialLinearity
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace PolynomialAffineCompiler
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open GaugeReplay (carryAdd)

def affine (r s x : Value) := add r (mul x s)

def step (r s c : Value) : List Value → List Value
  | [] => [c]
  | d::ds => add (mul r d) c :: step r s (mul s d) ds

def compile (r s : Value) : List Value → List Value
  | [] => []
  | c::cs => step r s c (compile r s cs)

private theorem carry_mul {u v : Value} (x : Value) (h : Same u v) :
    Same (mul x u) (mul x v) := by
  dsimp only [Same,mul] at h ⊢
  have p := congrArg (fun z : Int=>x.v*x.d*z) h
  simp only [timesComm,slide,switch] at p ⊢
  exact p

private theorem mul_comm (x y : Value) : mul x y=mul y x := by
  dsimp only [mul]
  congr 1 <;> exact timesComm _ _

private theorem carry_left {u v : Value} (x : Value) (h : Same u v) :
    Same (mul u x) (mul v x) := by
  rw [mul_comm u x,mul_comm v x]
  exact carry_mul x h

private theorem row_zero (x c : Value) : Same (add (mul x (atom 0)) c) c := by
  dsimp only [Same,add,mul,AdjacentSplice.plus,atom]
  rw [Int.mul_zero,zeroTimes,comm 0,Int.add_zero,slide]

private theorem reorder (a d c e : Int) : (a+d)+(c+e)=(a+(c+d))+e := by
  rw [asc a d (c+e),←asc d c e,comm d c,←asc a (c+d) e]

private theorem expand (r s x f d c : Value) :
    Same (add (mul x (add (mul (affine r s x) f) (mul s d))) (add (mul r d) c))
      (add (mul (affine r s x) (add (mul x f) d)) c) := by
  dsimp only [Same,affine,add,mul,AdjacentSplice.plus]
  conv =>
    lhs
    simp only [timesComm,slide,switch,distribute,distributeLeft]
  conv =>
    rhs
    simp only [timesComm,slide,switch,distribute,distributeLeft]
  exact reorder _ _ _ _

theorem step_eval (r s x c : Value) (cs : List Value) :
    Same (eval x (step r s c cs)) (add (mul (affine r s x) (eval x cs)) c) := by
  induction cs generalizing c with
  | nil => exact same_trans (row_zero x c) (row_zero (affine r s x) c).symm
  | cons d ds ih =>
    exact same_trans (carryAdd (carry_mul x (ih (mul s d))) rfl) (expand r s x (eval x ds) d c)

theorem exact_eval (r s x : Value) (cs : List Value) :
    Same (eval x (compile r s cs)) (eval (affine r s x) cs) := by
  induction cs with
  | nil => exact rfl
  | cons c cs ih =>
    exact same_trans (step_eval r s x c _) (carryAdd (carry_mul _ ih) rfl)

private theorem neg_same {u v : Value} (e : Same u v) : Same (OrientedCut.neg u) (OrientedCut.neg v) := by
  dsimp only [Same,OrientedCut.neg] at e ⊢
  rw [timesComm (-u.v),timesComm (-v.v),timesNeg,timesNeg,timesComm v.d u.v,timesComm u.d v.v,e]

theorem exact_increment (r s x y : Value) (cs : List Value) :
    Same (CompletedPacket.increment (fun z=>eval z (compile r s cs)) x y)
      (CompletedPacket.increment (fun z=>eval z cs) (affine r s x) (affine r s y)) :=
  carryAdd (exact_eval r s y cs) (neg_same (exact_eval r s x cs))

#print axioms expand
#print axioms step_eval
#print axioms exact_eval
#print axioms exact_increment
end PolynomialAffineCompiler
