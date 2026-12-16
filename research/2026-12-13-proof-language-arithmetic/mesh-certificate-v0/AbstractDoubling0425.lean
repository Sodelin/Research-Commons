import Tensor2Scalar0425
set_option autoImplicit false
namespace CoefficientPole.AbstractDoubling0425
open Tensor2Scalar0425 (Ops)

class Signs (R : Type) [Ops R] extends Neg R where
  negZero : -(Ops.z : R) = Ops.z
  involution : ∀ x : R, -(-x)=x

variable {R : Type} [Ops R] [Signs R]

structure H (R : Type) where
  a : R
  b : R
  c : R
  d : R

def add (x y : H R) : H R := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def neg (x : H R) : H R := ⟨-x.a,-x.b,-x.c,-x.d⟩
def conj (x : H R) : H R := ⟨x.a,-x.b,-x.c,-x.d⟩
def mul (x y : H R) : H R :=
  ⟨x.a*y.a+(-(x.b*y.b))+(-(x.c*y.c))+(-(x.d*y.d)),
   x.a*y.b+x.b*y.a+x.c*y.d+(-(x.d*y.c)),
   x.a*y.c+(-(x.b*y.d))+x.c*y.a+x.d*y.b,
   x.a*y.d+x.b*y.c+(-(x.c*y.b))+x.d*y.a⟩
def identity : H R := ⟨Ops.u,Ops.z,Ops.z,Ops.z⟩
def zero : H R := ⟨Ops.z,Ops.z,Ops.z,Ops.z⟩
def i : H R := ⟨Ops.z,Ops.u,Ops.z,Ops.z⟩
def j : H R := ⟨Ops.z,Ops.z,Ops.u,Ops.z⟩
def k : H R := ⟨Ops.z,Ops.z,Ops.z,Ops.u⟩

theorem quaternionBasis : mul (i : H R) i = neg identity ∧ mul (j : H R) j = neg identity ∧
    mul (k : H R) k = neg identity ∧ mul (i : H R) j = k ∧ mul (j : H R) i = neg k := by
  simp [mul,neg,identity,i,j,k,Ops.mulOne,Ops.mulZero,Ops.zeroMul,
    Ops.zeroAdd,Ops.addZero,Signs.negZero]

abbrev O (R : Type) := H R × H R

def doubled (x y : O R) : O R :=
  (add (mul x.1 y.1) (neg (mul (conj y.2) x.2)), add (mul y.2 x.1) (mul x.2 (conj y.1)))

theorem octonionExpressions :
    doubled (doubled ((i : H R),zero) (j,zero)) (zero,identity) = (zero,k) ∧
    doubled ((i : H R),zero) (doubled (j,zero) (zero,identity)) = (zero,neg k) := by
  simp [doubled,mul,add,neg,conj,zero,identity,i,j,k,Ops.mulOne,Ops.oneMul,Ops.mulZero,Ops.zeroMul,
    Ops.zeroAdd,Ops.addZero,Signs.negZero]

/-- Distinctness needs exactly the observed sign distinction here; the
    conclusion does not claim characteristic-independent nonassociativity. -/
theorem octonionNotAssociative (Hsign : (Ops.u : R) ≠ -Ops.u) :
    doubled (doubled ((i : H R),zero) (j,zero)) (zero,identity) ≠
    doubled ((i : H R),zero) (doubled (j,zero) (zero,identity)) := by
  have T := octonionExpressions (R:=R)
  rw [T.1,T.2]
  intro E
  exact Hsign (congrArg (fun p : O R => p.2.d) E)

#print axioms quaternionBasis
#print axioms octonionExpressions
#print axioms octonionNotAssociative
end CoefficientPole.AbstractDoubling0425
