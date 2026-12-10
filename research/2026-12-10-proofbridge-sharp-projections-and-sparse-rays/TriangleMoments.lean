import Std
namespace TriangleMoments
def h1 (a b c : Int) := a+b+c
def h2 (a b c : Int) := a*a+b*b+c*c+a*b+a*c+b*c
def h3 (a b c : Int) :=
  a*a*a+b*b*b+c*c*c+a*a*b+a*a*c+b*b*a+b*b*c+c*c*a+c*c*b+a*b*c

theorem elementary_two (a b c : Int) :
    h1 a b c * h1 a b c - h2 a b c = a*b+a*c+b*c := by
  unfold h1 h2
  simp only [Int.add_mul,Int.mul_add,Int.mul_comm]
  omega

theorem elementary_three (a b c : Int) :
    h3 a b c - h1 a b c * h2 a b c + h1 a b c * (a*b+a*c+b*c) = a*b*c := by
  unfold h1 h2 h3
  simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

def cubic (a b c d x y : Int) : Int :=
  a*x*x*x + b*x*x*y + c*x*y*y + d*y*y*y

/-- The discarded cubic coefficients form exactly a radial quadratic times a line. -/
theorem discarded_cubic (a b c d x y : Int) (h₁ : a=c) (h₂ : b=d) :
    cubic a b c d x y = (x*x+y*y)*(a*x+b*y) := by
  subst c
  subst d
  unfold cubic
  simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem powers_two (a b c : Int) :
    2*h2 a b c-h1 a b c*h1 a b c = a*a+b*b+c*c := by
  rw [show 2*h2 a b c = h2 a b c+h2 a b c by omega]
  unfold h1 h2
  simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem powers_three (a b c : Int) :
    3*h3 a b c-3*h1 a b c*h2 a b c+h1 a b c*h1 a b c*h1 a b c =
      a*a*a+b*b*b+c*c*c := by
  rw [show 3*h3 a b c = h3 a b c+h3 a b c+h3 a b c by omega]
  rw [show 3*h1 a b c = h1 a b c+h1 a b c+h1 a b c by omega]
  unfold h1 h2 h3
  simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

#print axioms powers_two
#print axioms powers_three
#print axioms discarded_cubic
#print axioms elementary_two
#print axioms elementary_three
end TriangleMoments
