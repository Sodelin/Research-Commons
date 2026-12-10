import Std

namespace ProjectionGeometry

def t5X (x y : Int) : Int := x - 2*y
def t5Y (x _y : Int) : Int := -x

theorem normalize_gardner (x y : Int) :
    -t5Y x y = x ∧
    -(t5X x y + t5Y x y) = 2*y ∧
    -t5X x y = -x+2*y ∧
    -(t5X x y+5*t5Y x y) = 2*(2*x+y) := by
  unfold t5X t5Y
  omega

abbrev Point := Int × Int
def det (p q : Point) : Int := p.1*q.2-p.2*q.1
def tri (p q r : Point) : Int := det p q+det q r+det r p

theorem triangle_split (a b c p : Point) :
    tri a b p + tri b c p + tri c a p = tri a b c := by
  unfold tri det
  simp only [Int.mul_comm]
  omega

theorem triangle_sum_positive (a b c p : Point)
    (hab : 0 ≤ tri a b p) (hbc : 0 ≤ tri b c p) (_hca : 0 ≤ tri c a p)
    (h : 0 < tri a b c) :
    0 < tri a b p ∨ 0 < tri b c p ∨ 0 < tri c a p := by
  have hs := triangle_split a b c p
  omega

/-- With two points of an interval on opposite sides of another interval,
    every interior point of that intervening interval is retained. -/
theorem covers_intervening (left x b0 b1 y right : Int)
    (h₁ : left<x) (h₂ : x≤b0) (_h₃ : b0<b1) (h₄ : b1≤y) (h₅ : y<right) :
    ∀ k, b0<k → k<b1 → left<k ∧ k<right := by
  intro k hk hl
  constructor <;> omega

#print axioms normalize_gardner
#print axioms triangle_split
#print axioms covers_intervening
end ProjectionGeometry
