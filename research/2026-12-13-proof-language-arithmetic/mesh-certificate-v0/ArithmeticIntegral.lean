import Init
import Init.Omega
set_option autoImplicit false
namespace ArithmeticIntegral

def squares : Nat → Int
  | 0 => 0
  | n+1 => squares n + Int.ofNat n * Int.ofNat n

theorem exact_square_sum (n : Nat) :
    6*squares n=2*(Int.ofNat n*Int.ofNat n*Int.ofNat n)-3*(Int.ofNat n*Int.ofNat n)+Int.ofNat n := by
  induction n with
  | zero => decide
  | succ n ih =>
    let v := Int.ofNat n
    have step : Int.ofNat (n+1)=v+1 := Int.natCast_succ n
    change 6*(squares n+v*v)=
      2*(Int.ofNat (n+1)*Int.ofNat (n+1)*Int.ofNat (n+1))-
      3*(Int.ofNat (n+1)*Int.ofNat (n+1))+Int.ofNat (n+1)
    rw [step]
    change 6*squares n=2*(v*v*v)-3*(v*v)+v at ih
    simp only [Int.add_mul,Int.mul_add,Int.mul_one,Int.one_mul]
    omega

-- The area under the square sampler on the unit interval.
-- Left sum = squares n / n³. The certified limit is one third.
theorem square_left_receipt (n : Nat) :
    let v := Int.ofNat n
    0≤2*(v*v*v)-6*squares n ∧ 2*(v*v*v)-6*squares n≤3*(v*v) := by
  dsimp only
  let v := Int.ofNat n
  have h := exact_square_sum n
  have p : 0≤v := Int.ofNat_zero_le _
  have q : v≤v*v := by
    by_cases z : n=0
    · simp [v,z]
    · have one : (1:Int)≤v := by
        change Int.ofNat 1≤Int.ofNat n
        exact Int.ofNat_le.mpr (Nat.pos_of_ne_zero z)
      have b := Int.mul_le_mul_of_nonneg_right (b:=v) one p
      simpa only [Int.one_mul] using b
  change 0≤2*(v*v*v)-6*squares n ∧ 2*(v*v*v)-6*squares n≤3*(v*v)
  change 6*squares n=2*(v*v*v)-3*(v*v)+v at h
  omega

theorem square_left_at_precision (n k : Nat) (h : k≤2*n) :
    let v := Int.ofNat n
    Int.ofNat k*(2*(v*v*v)-6*squares n)≤6*(v*v*v) := by
  dsimp only
  let v := Int.ofNat n
  have hk : Int.ofNat k≤2*v := by
    have z := Int.ofNat_le.mpr h
    rw [Int.natCast_mul] at z
    exact z
  have l := Int.mul_le_mul_of_nonneg_left (c:=Int.ofNat k) (square_left_receipt n).2 (Int.ofNat_zero_le _)
  have r := Int.mul_le_mul_of_nonneg_right (c:=3*(v*v)) hk
    (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.ofNat_zero_le _) (Int.ofNat_zero_le _)))
  have rhs : (2*v)*(3*(v*v))=6*(v*v*v) := by
    calc
      _ = (2*3)*(v*v*v) := by ac_rfl
      _ = _ := rfl
  rw [rhs] at r
  exact Int.le_trans l r

-- Midpoint defect: clearing the area denominators leaves exactly the cube of the width.
theorem square_midpoint_defect (x h : Int) :
    4*((x+h)*(x+h)*(x+h)-x*x*x)-3*h*((2*x+h)*(2*x+h))=h*h*h := by
  simp only [Int.mul_sub,Int.mul_add,Int.add_mul]
  have p₁ : 4*(x*h*x)=4*(x*x*h) := by ac_rfl
  have p₂ : 4*(h*x*x)=4*(x*x*h) := by ac_rfl
  have p₃ : 4*(x*h*h)=4*(h*h*x) := by ac_rfl
  have p₄ : 4*(h*x*h)=4*(h*h*x) := by ac_rfl
  rw [p₁,p₂,p₃,p₄]
  have a : 3*h*(2*x*(2*x))=4*(x*x*h)+4*(x*x*h)+4*(x*x*h) := by
    calc
      _ = (3*2*2)*(x*x*h) := by ac_rfl
      _ = _ := by
        rw [show (3:Int)*2*2=4+4+4 by decide]
        simp only [Int.add_mul]
  have b₁ : 3*h*(2*x*h)=6*(h*h*x) := by
    calc
      _ = (3*2)*(h*h*x) := by ac_rfl
      _ = _ := rfl
  have b₂ : 3*h*(h*(2*x))=6*(h*h*x) := by
    calc
      _ = (3*2)*(h*h*x) := by ac_rfl
      _ = _ := rfl
  have c : 3*h*(h*h)=3*(h*h*h) := by ac_rfl
  rw [a,b₁,b₂,c]
  omega

-- A bounded denominator turns a narrow approximate equality into exact equality.
theorem bounded_denominator_rigidity (a p d D : Int) (dp : 0<d) (cap : d≤D)
    (lo : -d<D*(a-p*d)) (hi : D*(a-p*d)<d) : a=p*d := by
  have pos : 0≤D := by omega
  by_cases e : a=p*d
  · exact e
  · have sides : 1≤a-p*d ∨ 1≤p*d-a := by omega
    rcases sides with left|right
    · have q := Int.mul_le_mul_of_nonneg_left (c:=D) left pos
      rw [Int.mul_one] at q
      omega
    · have q := Int.mul_le_mul_of_nonneg_left (c:=D) right pos
      have opposite : p*d-a= -(a-p*d) := by omega
      rw [Int.mul_one,opposite,Int.mul_neg] at q
      omega

theorem bounded_denominator_boundary (p D : Int) (hp : 0<D) :
    p*D+1≠p*D ∧ D*((p*D+1)-p*D)=D := by
  constructor
  · omega
  · have e : (p*D+1)-p*D=1 := by omega
    rw [e,Int.mul_one]

#print axioms bounded_denominator_rigidity
#print axioms square_midpoint_defect
#print axioms exact_square_sum
#print axioms square_left_at_precision
end ArithmeticIntegral
