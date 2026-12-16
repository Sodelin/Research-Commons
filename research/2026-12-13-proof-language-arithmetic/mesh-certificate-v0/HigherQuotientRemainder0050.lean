import SymbolicQuotientSecant0040
import PolynomialIntegralScalar
set_option autoImplicit false
namespace CoefficientPole.HigherQuotientRemainder0050
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open FiniteHornerModulus (eval)
open EndpointMotion (add)
open OrientedCut (neg)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open PolynomialIntegralScalar (coefficients eval_scale)
open PolynomialIntegralLinearity (merge eval_add)
open RationalShiftFactor0000 (power)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E)
open MasonGuardPacket (inverseStock)
open SymbolicShift0000 (expand)
local notation "M" => RealLinear.mul

def head : List Value → Value
  | [] => atom 0
  | c::_ => c

def step (B A : List Value) : List Value :=
  merge (coefficients (head B) A.tail) (coefficients (neg (head A)) B.tail)

def residual (B : List Value) : Nat → List Value → List Value
  | 0,A => A
  | j+1,A => residual B j (step B A)

def jetPrefix (B : List Value) : Nat → List Value → List Value
  | 0,_ => []
  | j+1,A => M (power (head B) j) (head A) :: jetPrefix B j (step B A)

def slots (p : Row) (l : Nat) (x : Value) : List Value :=
  coefficients (inverseStock p) (((expand p.num).drop l).map (E x))

def coefficient (B A : List Value) (j : Nat) : Value :=
  M (head (residual B j A)) (RationalProgram.inv (power (head B) (j+1)))

private theorem comm (a b : Value) : Same (M a b) (M b a) := by
  simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem evalSlots (p : Row) (l : Nat) (x y : Value) :
    Same (eval (SymbolicResidual0015.disp x y) (slots p l x))
      (NamedLeadingBivariate0010.suffix p l x y) :=
  same_trans (eval_scale ..) (comm ..)

private theorem evalDecomp (h : Value) (A : List Value) :
    Same (eval h A) (add (M h (eval h A.tail)) (head A)) := by
  cases A with
  | nil => simp [eval,head,Same,add,AdjacentSplice.plus,RealLinear.mul,atom]
  | cons a as => rfl

theorem evalStep (B A : List Value) (h : Value) :
    Same (eval h (step B A))
      (add (M (eval h A.tail) (head B)) (M (eval h B.tail) (neg (head A)))) :=
  same_trans (eval_add ..) (carryAdd (eval_scale ..) (eval_scale ..))

private theorem firstAlgebra (a b u v h : Value) :
    Same (M b (add (M h u) a))
      (add (M a (add (M h v) b)) (M h (add (M u b) (M v (neg a))))) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,OrientedCut.neg,
    Int.add_mul,Int.mul_add,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem first (B A : List Value) (h : Value) :
    Same (M (head B) (eval h A))
      (add (M (head A) (eval h B)) (M h (eval h (step B A)))) :=
  same_trans (prod rfl (evalDecomp h A))
    (same_trans (firstAlgebra ..)
      (carryAdd (prod rfl (evalDecomp h B).symm) (prod rfl (evalStep B A h).symm)))

private theorem expandStage (b p a : Value) :
    Same (M (M b p) a) (M p (M b a)) := by
  simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem distributeStage (p c d h s : Value) :
    Same (M p (add (M c d) (M h s))) (add (M (M p c) d) (M h (M p s))) := by
  simp [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.add_mul,Int.mul_add,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem collectStage (p c d h t f r : Value) :
    Same (add (M (M p c) d) (M h (add (M d t) (M f r))))
      (add (M d (add (M h t) (M p c))) (M (M h f) r)) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.add_mul,Int.mul_add]
  ac_rfl

/-- An arbitrary-order division-free jet certificate. The numerator of
    the retained jetPrefix is scaled by the same power b₀^j as the original
    numerator; the unseen residual has exactly the displayed h^j factor. -/
theorem cleared (B A : List Value) (h : Value) (j : Nat) :
    Same (M (power (head B) j) (eval h A))
      (add (M (eval h B) (eval h (jetPrefix B j A)))
        (M (power h j) (eval h (residual B j A)))) := by
  induction j generalizing A with
  | zero =>
    simp [jetPrefix,residual,eval,power,Same,add,AdjacentSplice.plus,RealLinear.mul,atom,Int.mul_assoc]
  | succ j ih =>
    change Same (M (M (head B) (power (head B) j)) (eval h A))
      (add (M (eval h B) (add (M h (eval h (jetPrefix B j (step B A)))) (M (power (head B) j) (head A))))
        (M (M h (power h j)) (eval h (residual B j (step B A)))))
    exact same_trans (expandStage ..)
      (same_trans (prod rfl (first B A h))
        (same_trans (distributeStage ..) (same_trans (carryAdd rfl (prod rfl (ih (step B A)))) (collectStage ..))))

#print axioms evalSlots
#print axioms first
#print axioms cleared
end CoefficientPole.HigherQuotientRemainder0050
