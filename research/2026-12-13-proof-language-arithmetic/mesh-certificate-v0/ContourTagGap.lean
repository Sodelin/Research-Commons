import GeometricShares
import GaussianReciprocal
set_option autoImplicit false
namespace ContourTagGap
open GaussianCleared
open GeometricShares (circleDen circleNum)

def chordNum (d a b : Int) : G :=
  sub (scale (circleDen d b) (circleNum d a))
      (scale (circleDen d a) (circleNum d b))

-- The reciprocal of unit z(c) is its conjugate. Thus this gives
-- the tagged reciprocal response numerator, without taking an inverse.
def taggedNum (d a b c : Int) : G :=
  mul (chordNum d a b) (conj (circleNum d c))

theorem mul_sub_right (x y z : G) :
    sub (mul x y) (mul x z) = mul x (sub y z) := by
  apply Prod.ext <;>
    simp only [sub,mul,Int.mul_sub,Int.sub_mul] <;> omega

theorem conj_sub (x y : G) : sub (conj x) (conj y) = conj (sub x y) := by
  apply Prod.ext <;> simp only [sub,conj] <;> omega

theorem scale_mul_right (C : Int) (x y : G) :
    scale C (mul x y) = mul x (scale C y) := by
  apply Prod.ext <;> simp only [scale,mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem scale_conj (C : Int) (x : G) :
    scale C (conj x) = conj (scale C x) := by
  apply Prod.ext <;> simp only [scale,conj,Int.mul_neg,Prod.mk.injEq]

theorem norm_conj (x : G) : normSq (conj x) = normSq x := by
  simp only [conj,normSq,Int.mul_neg,Int.neg_mul,Int.neg_neg]

theorem tag_gap (d a b c e : Int) :
    sub (scale (circleDen d e) (taggedNum d a b c))
        (scale (circleDen d c) (taggedNum d a b e)) =
      mul (chordNum d a b) (conj (chordNum d c e)) := by
  unfold taggedNum
  rw [scale_mul_right,scale_mul_right,mul_sub_right,scale_conj,scale_conj,conj_sub]
  rfl

theorem chord_norm (d a b : Int) :
    normSq (chordNum d a b)=(((d+d)*(a-b))*((d+d)*(a-b)))*(circleDen d a*circleDen d b) :=
  GeometricShares.circle_chord_sq d a b

-- Multiply by the common positive denominator outside this theorem to
-- interpret these as rational tagged readings. No square root is used.
theorem tag_gap_norm (d a b c e : Int) :
    normSq (sub (scale (circleDen d e) (taggedNum d a b c))
        (scale (circleDen d c) (taggedNum d a b e))) =
    ((((d+d)*(a-b))*((d+d)*(a-b)))*(circleDen d a*circleDen d b)) *
    ((((d+d)*(c-e))*((d+d)*(c-e)))*(circleDen d c*circleDen d e)) := by
  rw [tag_gap,norm_mul,norm_conj,chord_norm,chord_norm]

#print axioms tag_gap
#print axioms tag_gap_norm
end ContourTagGap
