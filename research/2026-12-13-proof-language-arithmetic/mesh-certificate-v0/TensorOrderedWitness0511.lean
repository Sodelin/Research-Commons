import TensorDiagonal0511
set_option autoImplicit false
namespace CoefficientPole.TensorOrderedWitness0511
open Tensor2Scalar0425
variable {R : Type} [Ops R]
def scalar (assoc : ∀ x y z : R, (x+y)+z=x+(y+z)) (comm : ∀ x y : R, x+y=y+x) :
    Action R R := ⟨(· + ·),(· * ·),assoc,comm,Ops.addMul,Ops.mulAssoc,Ops.mulAdd⟩
def readAB (x y : V R) := x.a*y.b

theorem concrete (assoc : ∀ x y z : R, (x+y)+z=x+(y+z)) (comm : ∀ x y : R, x+y=y+x)
    (diff : (Ops.u : R) ≠ Ops.z) :
    ∃ g, Bilinear (scalar assoc comm) g ∧ (∀ z, readAB z z=g z z) ∧
      lift (scalar assoc comm) readAB (outer e₀ e₁) ≠ lift (scalar assoc comm) g (outer e₀ e₁) := by
  have h : Bilinear (scalar assoc comm) readAB := by
    constructor
    · intro x y z; exact Ops.addMul x.a y.a z.b
    · intro x y z; exact Ops.mulAdd x.a y.b z.b
    · intro n x y; exact Ops.mulAssoc n x.a y.b
    · intro n x y
      change x.a*(n*y.b) = n*(x.a*y.b)
      rw [←Ops.mulAssoc,Ops.mulComm x.a n,Ops.mulAssoc]
  apply TensorDiagonal0511.invisibleSwap _ h
  change (Ops.u : R)*Ops.u ≠ Ops.z*Ops.z
  rw [Ops.mulOne,Ops.zeroMul]
  exact diff

#print axioms concrete
end CoefficientPole.TensorOrderedWitness0511
