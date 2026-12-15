import CompactQuadratic1950
set_option autoImplicit false
namespace CoefficientPole.CompactQuadraticAlias
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same)
open RationalProgram (eval)
theorem exact (x : Value) :
    Same (eval CompactQuadratic.denom x)
      (eval (QuotientPacket.expression [atom 1,atom 0,atom 1]) x) := by
  simp [CompactQuadratic.denom,QuotientPacket.expression,eval,Same,RealLinear.mul,
    EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
#print axioms exact
end CoefficientPole.CompactQuadraticAlias
