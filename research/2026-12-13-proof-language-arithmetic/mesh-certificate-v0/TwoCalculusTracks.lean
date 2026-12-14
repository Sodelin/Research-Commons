import Init
set_option autoImplicit false
namespace TwoCalculusTracks
def gap (h lo hi : Int) : Int := h*(hi-lo)
theorem halves_gap (h lo mid hi : Int) :
    2*(gap h lo mid+gap h mid hi)=gap (2*h) lo hi := by
  unfold gap
  rw [←Int.mul_add,Int.mul_assoc]
  rw [show mid-lo+(hi-mid)=hi-lo by omega]

def squareGap (a b : Nat) : Nat := (b-a)*(b*b-a*a)
def totalGap (cells : List (Nat × Nat)) : Nat :=
  (cells.map (fun ab => squareGap ab.1 ab.2)).foldl (·+·) 0
def start : List (Nat×Nat) := [(0,4),(4,12),(12,16)]
def first : List (Nat×Nat) := [(0,4),(4,8),(8,12),(12,16)]
def second : List (Nat×Nat) := [(0,4),(4,8),(8,12),(12,14),(14,16)]
theorem start_exact : totalGap start=1536 := by decide
theorem first_exact : totalGap first=1024 := by decide
theorem second_exact : totalGap second=800 := by decide
theorem exact_tolerance_crossing :
    4096 < 5*totalGap first ∧ 5*totalGap second ≤ 4096 := by decide

theorem moving_cut_residual (d h : Int) :
    let dt := (d+h)*(d+h)-d*d
    let di := 4*d*h+dt
    di-3*dt = -(2*(h*h)) := by
  dsimp only
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm h d,Int.mul_assoc 4 d h]
  omega

#print axioms halves_gap
#print axioms exact_tolerance_crossing
#print axioms moving_cut_residual
end TwoCalculusTracks
