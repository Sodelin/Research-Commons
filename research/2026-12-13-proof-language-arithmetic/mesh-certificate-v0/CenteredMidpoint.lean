import MidpointStrip
set_option autoImplicit false
namespace MovingStrip
theorem centered_budget (s h : Int) : budget 0 s 0 h = s*(h*h) := by
  simp [budget]

theorem centered_midpoint_error (s h : Int) (left right : List (Int×Int))
    (hl : midpointFits 0 s 0 left) (hr : midpointFits 0 s 0 right)
    (l : length (midpointRows left)=h) (r : length (midpointRows right)=h) :
    -(2*(s*(h*h))) ≤ residual (midpointRows left)+residual (midpointRows right) ∧
      residual (midpointRows left)+residual (midpointRows right) ≤ 2*(s*(h*h)) := by
  have a := midpoint_signed 0 s 0 left hl
  have b := midpoint_signed 0 s 0 right hr
  dsimp only at a b
  rw [l,centered_budget] at a
  rw [r,centered_budget] at b
  rw [show 2*(s*(h*h))=s*(h*h)+s*(h*h) by omega, Int.neg_add]
  exact ⟨Int.add_le_add a.1 b.1,Int.add_le_add a.2.1 b.2.1⟩

def totalWidthSquares : List (Int×Int) → Int
  | [] => 0
  | p::rs => p.1*p.1 + totalWidthSquares rs

def centeredFits (s : Int) : List (Int×Int) → Prop
  | [] => True
  | p::rs => -(2*(s*(p.1*p.1)))≤p.2 ∧ p.2≤2*(s*(p.1*p.1)) ∧ centeredFits s rs

theorem sum_centered (s : Int) (cells : List (Int×Int)) (h : centeredFits s cells) :
    -(2*(s*totalWidthSquares cells)) ≤ residual cells ∧
    residual cells ≤ 2*(s*totalWidthSquares cells) := by
  induction cells with
  | nil => simp [totalWidthSquares,residual]
  | cons c cs ih =>
    obtain ⟨a,b,e⟩ := h
    have ⟨lo,hi⟩ := ih e
    simp only [residual,totalWidthSquares,Int.mul_add,Int.neg_add]
    exact ⟨Int.add_le_add a lo,Int.add_le_add b hi⟩

#print axioms centered_midpoint_error
#print axioms sum_centered
end MovingStrip
