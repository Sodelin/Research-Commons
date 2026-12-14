import Init
import Init.Omega
set_option autoImplicit false

namespace ReverseBisection

def choose (estimate : Nat → Nat → Int) (j i : Nat) : Nat :=
  if estimate (j+1) (2*i+1) ≤ estimate (j+1) (2*i) then 2*i else 2*i+1

def path (estimate : Nat → Nat → Int) : Nat → Nat
  | 0 => 0
  | j+1 => choose estimate j (path estimate j)

theorem choose_bounds (estimate : Nat → Nat → Int) (j i : Nat) :
    2*i≤choose estimate j i ∧ choose estimate j i≤2*i+1 := by
  unfold choose
  split <;> omega

theorem one_loss (slope estimate : Nat → Nat → Int) (err : Nat → Int)
    (average : ∀ j i, 2*slope j i=slope (j+1) (2*i)+slope (j+1) (2*i+1))
    (accuracy : ∀ j i, slope (j+1) i-err j≤estimate (j+1) i ∧
      estimate (j+1) i≤slope (j+1) i+err j)
    (j i : Nat) :
    slope j i-2*err j≤slope (j+1) (choose estimate j i) := by
  have a := average j i
  have l := accuracy j (2*i)
  have r := accuracy j (2*i+1)
  unfold choose
  split <;> omega

def bill (err : Nat → Int) : Nat → Int
  | 0 => 0
  | j+1 => bill err j+2*err j

theorem path_margin (slope estimate : Nat → Nat → Int) (err : Nat → Int)
    (average : ∀ j i, 2*slope j i=slope (j+1) (2*i)+slope (j+1) (2*i+1))
    (accuracy : ∀ j i, slope (j+1) i-err j≤estimate (j+1) i ∧
      estimate (j+1) i≤slope (j+1) i+err j)
    (j : Nat) :
    slope 0 0-bill err j≤slope j (path estimate j) := by
  induction j with
  | zero => simp [path,bill]
  | succ j ih =>
    have step := one_loss slope estimate err average accuracy j (path estimate j)
    change slope 0 0-(bill err j+2*err j)≤slope (j+1) (choose estimate j (path estimate j))
    omega

theorem descendant_bracket (estimate : Nat → Nat → Int) (j n : Nat) :
    2^n*path estimate j≤path estimate (j+n) ∧
      path estimate (j+n)<2^n*(path estimate j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t := choose_bounds estimate (j+n) (path estimate (j+n))
    change _ ≤ choose estimate (j+n) (path estimate (j+n)) ∧
      choose estimate (j+n) (path estimate (j+n)) < _
    rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.mul_assoc]
    omega

-- When the two endpoint costs are obtained at the common anchor, no derivative
-- of a moving pair need be supplied. The anchor increments telescope exactly.
theorem anchored_cap (X A Y : Int) (P Q R U : Int)
    (left : Q-P≤U*(A-X)) (right : R-Q≤U*(Y-A)) :
    R-P≤U*(Y-X) := by
  simp only [Int.mul_sub] at *
  omega

-- This is contradiction closure using explicitly supplied eventual certification
-- at the nested location, not a proof that the certificate can always be built.
theorem no_excess_when_eventually_capped (slope estimate : Nat → Nat → Int) (err : Nat → Int)
    (U B : Int)
    (average : ∀ j i, 2*slope j i=slope (j+1) (2*i)+slope (j+1) (2*i+1))
    (accuracy : ∀ j i, slope (j+1) i-err j≤estimate (j+1) i ∧
      estimate (j+1) i≤slope (j+1) i+err j)
    (budget : ∀ j, bill err j≤B)
    (eventual : ∃ j, slope j (path estimate j)≤U) : slope 0 0≤U+B := by
  obtain ⟨j,hj⟩ := eventual
  have h := path_margin slope estimate err average accuracy j
  have q := budget j
  omega

-- A native selector can compare midpoint heights, not divide noisy slopes.
theorem midpoint_comparison_guard (L M R l m r e : Int)
    (hl : L-e≤l ∧ l≤L+e) (hm : M-e≤m ∧ m≤M+e) (hr : R-e≤r ∧ r≤R+e) :
    R-L-4*e≤(if l+r≤2*m then 2*(M-L) else 2*(R-M)) := by
  split <;> omega

-- Exact numerator of the primitive x/(1+x) on a rational grid.
theorem reciprocal_square_increment (d u v : Int) :
    v*(d+u)-u*(d+v)=d*(v-u) := by
  simp only [Int.mul_add,Int.mul_sub]
  rw [Int.mul_comm v d,Int.mul_comm u d,Int.mul_comm v u]
  omega

-- The primitive's secant lies between the two endpoint heights of (1+x)^(-2).
theorem reciprocal_square_endpoint_products (d u v : Int) (pos : 0<d+u) (ord : u≤v) :
    (d+u)*(d+u)≤(d+u)*(d+v) ∧ (d+u)*(d+v)≤(d+v)*(d+v) := by
  have xu : d+u≤d+v := by omega
  exact ⟨Int.mul_le_mul_of_nonneg_left xu (by omega),
    Int.mul_le_mul_of_nonneg_right xu (by omega)⟩

#print axioms reciprocal_square_increment
#print axioms midpoint_comparison_guard
#print axioms descendant_bracket
#print axioms no_excess_when_eventually_capped
end ReverseBisection
