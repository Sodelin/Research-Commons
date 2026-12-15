import EvenTail1955
set_option autoImplicit false
namespace CoefficientPole.CompactEven1955
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same)
open RationalProgram (Form)
open FiniteHornerModulus (eval)

private theorem value_ext {a b : Value} (V : a.v=b.v) (D : a.d=b.d) : a=b := by
  cases a; cases b
  cases V; cases D
  rfl

def square (x : Value) : Value := RealLinear.mul x x

private theorem zeroThen (x y : Value) :
    RealLinear.mul x (EndpointMotion.add (RealLinear.mul x y) (atom 0)) =
      RealLinear.mul (square x) y := by
  apply value_ext <;> simp [RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,square,Int.mul_assoc]

theorem evenEval (x c : Value) (cs : List Value) :
    Same (eval x (c::EvenTail.tail cs)) (eval (square x) (c::cs)) := by
  induction cs generalizing c with
  | nil =>
    simp [Same,eval,EvenTail.tail,square,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  | cons d ds ih =>
    change Same (EndpointMotion.add
        (RealLinear.mul x (EndpointMotion.add (RealLinear.mul x (eval x (d::EvenTail.tail ds))) (atom 0))) c)
      (EndpointMotion.add (RealLinear.mul (square x) (eval (square x) (d::ds))) c)
    rw [zeroThen]
    exact GaugeReplay.carryAdd
      (CubicTiltFTC.prod (show Same (square x) (square x) from rfl) (ih d))
      (show Same c c from rfl)

def form : List Value → Form
  | [] => .const (atom 0)
  | c::cs => .sum (.prod (.prod .input .input) (form cs)) (.const c)

theorem form_eval (x : Value) (cs : List Value) :
    RationalProgram.eval (form cs) x = eval (square x) cs := by
  induction cs with
  | nil => rfl
  | cons c cs I =>
    change EndpointMotion.add (RealLinear.mul (square x) (RationalProgram.eval (form cs) x)) c =
      EndpointMotion.add (RealLinear.mul (square x) (eval (square x) cs)) c
    rw [I]

theorem form_exact (x c : Value) (cs : List Value) :
    Same (RationalProgram.eval (form (c::cs)) x)
      (RationalProgram.eval (QuotientPacket.expression (c::EvenTail.tail cs)) x) := by
  rw [form_eval,QuotientPacket.expression_eval]
  exact (evenEval x c cs).symm

#print axioms evenEval
#print axioms form_eval
#print axioms form_exact

end CoefficientPole.CompactEven1955
