import Init
set_option autoImplicit false
namespace MovingStrip
def length : List (Int × Int) → Int
  | [] => 0
  | x::xs => x.1 + length xs
def residual : List (Int × Int) → Int
  | [] => 0
  | x::xs => x.2 + residual xs
def budget (t s x w : Int) : Int := t*w + s*(w*(2*x+w))
def fits (t s : Int) : Int → List (Int × Int) → Prop
  | _, [] => True
  | x, r::rs => -budget t s x r.1 ≤ r.2 ∧ r.2 ≤ budget t s x r.1 ∧
     fits t s (x+r.1) rs

theorem moment_step (x w : Int) :
    w*(2*x+w) = (x+w)*(x+w)-x*x := by
  calc
    _ = 2*(x*w)+w*w := by
      rw [Int.mul_add]
      exact congrArg (fun a : Int => a+w*w) (by ac_rfl)
    _ = _ := by
      rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm w x]
      omega

theorem exact_budget (t s x w h : Int) :
    budget t s x w + budget t s (x+w) h = budget t s x (w+h) := by
  unfold budget
  rw [moment_step x w,moment_step (x+w) h,moment_step x (w+h)]
  have e : (x+w)*(x+w)-x*x + ((x+w+h)*(x+w+h)-(x+w)*(x+w)) =
      (x+(w+h))*(x+(w+h))-x*x := by
    rw [Int.add_assoc x w h]
    omega
  have e' := congrArg (fun z : Int => s*z) e
  simp only [Int.mul_add s ((x+w)*(x+w)-x*x)] at e'
  rw [Int.mul_add t w h]
  omega

theorem strip_bounds (t s x : Int) (rs : List (Int×Int)) (h : fits t s x rs) :
    -budget t s x (length rs) ≤ residual rs ∧ residual rs ≤ budget t s x (length rs) := by
  induction rs generalizing x with
  | nil => simp [budget,length,residual]
  | cons r rs ih =>
    have h' := h
    simp only [fits] at h'
    obtain ⟨lo,hi,rest⟩ := h'
    have e := ih (x+r.1) rest
    simp only [length,residual,←exact_budget,Int.neg_add]
    exact ⟨Int.add_le_add lo e.1, Int.add_le_add hi e.2⟩

theorem oriented_strip_bounds (t s x : Int) (rs : List (Int×Int)) (h : fits t s x rs) :
    -budget t s x (length rs) ≤ -residual rs ∧ -residual rs ≤ budget t s x (length rs) := by
  have z := strip_bounds t s x rs h
  exact ⟨Int.neg_le_neg z.2, by simpa only [Int.neg_neg] using Int.neg_le_neg z.1⟩

#print axioms moment_step
#print axioms exact_budget
#print axioms strip_bounds
#print axioms oriented_strip_bounds
end MovingStrip
