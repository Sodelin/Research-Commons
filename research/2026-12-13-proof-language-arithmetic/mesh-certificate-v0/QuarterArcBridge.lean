import GeometricShares
import Init
import Init.Omega
set_option autoImplicit false

namespace QuarterArcBridge
def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n+f n

theorem total_sub (f g : Nat → Int) (n : Nat) :
    total f n-total g n=total (fun i => f i-g i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,←ih]; omega

theorem total_le (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → f i≤g i) : total f n≤total g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem total_scale (f : Nat → Int) (n : Nat) (a : Int) :
    total (fun i => a*f i) n=a*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Int.mul_add]

theorem total_adjacent (f : Nat → Int) (n : Nat) :
    total (fun i => f i-f (i+1)) n=f 0-f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; omega

def lower (w speed : Nat → Int) (n : Nat) : Int :=
  total (fun i => w i*speed (i+1)) n
def upper (w speed : Nat → Int) (n : Nat) : Int :=
  total (fun i => w i*speed i) n

theorem bracket_width (w speed : Nat → Int) (n : Nat) (H : Int)
    (mon : ∀ i, i<n → speed (i+1)≤speed i)
    (mesh : ∀ i, i<n → w i≤H) :
    upper w speed n-lower w speed n≤H*(speed 0-speed n) := by
  unfold lower upper
  rw [total_sub]
  calc
    _ ≤ total (fun i => H*(speed i-speed (i+1))) n := by
      apply total_le
      intro i hi
      rw [←Int.mul_sub]
      exact Int.mul_le_mul_of_nonneg_right (mesh i hi) (by have h:=mon i hi; omega)
    _ = _ := by rw [total_scale,total_adjacent]

def den (d t : Int) : Int := d*d+t*t
def SpeedReceipt (d Q t v : Int) : Prop :=
  0≤v ∧ den d t*v=2*(d*d)*Q

theorem speed_antitone (d Q s t u v : Int)
    (hd : 0<d) (hs : 0≤s) (hst : s≤t)
    (left : SpeedReceipt d Q s u) (right : SpeedReceipt d Q t v) : v≤u := by
  have ht : 0≤t := by omega
  have sq := Int.le_trans (Int.mul_le_mul_of_nonneg_right hst hs)
    (Int.mul_le_mul_of_nonneg_left hst ht)
  have den_le : den d s≤den d t := Int.add_le_add (Int.le_refl _) sq
  have den_pos : 0<den d s :=
    Int.add_pos_of_pos_of_nonneg (Int.mul_pos hd hd) (Int.mul_nonneg hs hs)
  by_cases h : v≤u
  · exact h
  · have strict := Int.mul_lt_mul_of_pos_left (show u<v by omega) den_pos
    have weak := Int.mul_le_mul_of_nonneg_right den_le right.1
    have eq := left.2.trans right.2.symm
    omega

theorem cancel_left (d x y : Int) (hd : 0<d) (h : d*x=d*y) : x=y := by
  by_cases e : x<y
  · have t := Int.mul_lt_mul_of_pos_left e hd
    omega
  · by_cases e' : y<x
    · have t := Int.mul_lt_mul_of_pos_left e' hd
      omega
    · omega

theorem speed_start (d Q v : Int) (hd : 0<d) (h : SpeedReceipt d Q 0 v) : v=2*Q := by
  apply cancel_left (d*d) _ _ (Int.mul_pos hd hd)
  have z := h.2
  simp only [den,Int.zero_mul,Int.add_zero] at z
  rw [z]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem speed_end (d Q v : Int) (hd : 0<d) (h : SpeedReceipt d Q d v) : v=Q := by
  have a : 0<2*(d*d) := Int.mul_pos (by decide) (Int.mul_pos hd hd)
  apply cancel_left (2*(d*d)) _ _ a
  have e : den d d=2*(d*d) := by unfold den; omega
  simpa only [e] using h.2

-- Node coordinates are scaled by d; rational speeds by Q.
-- Physical brackets therefore have common denominator d*Q.
theorem actual_bracket (node speed : Nat → Int) (n : Nat) (d Q H : Int)
    (hd : 0<d) (start : node 0=0) (last : node n=d)
    (nonneg : ∀ i, i<n → 0≤node i)
    (ordered : ∀ i, i<n → node i≤node (i+1))
    (mesh : ∀ i, i<n → node (i+1)-node i≤H)
    (receipt : ∀ i, i≤n → SpeedReceipt d Q (node i) (speed i)) :
    upper (fun i => node (i+1)-node i) speed n-
      lower (fun i => node (i+1)-node i) speed n ≤ H*Q := by
  have st := receipt 0 (Nat.zero_le n)
  rw [start] at st
  have en := receipt n (Nat.le_refl n)
  rw [last] at en
  have h := bracket_width (fun i => node (i+1)-node i) speed n H
    (fun i hi => speed_antitone d Q (node i) (node (i+1)) _ _ hd (nonneg i hi)
      (ordered i hi) (receipt i (by omega)) (receipt (i+1) (by omega))) mesh
  rw [speed_start d Q (speed 0) hd st,speed_end d Q (speed n) hd en] at h
  have e : 2*Q-Q=Q := by omega
  simpa only [e] using h

-- The analysis adapter: two readings certified in this same bracket at
-- this precision cannot differ by more than that bracket, in either sign.
theorem shared_precision (L U a b H Q d k : Int)
    (hA : L≤a ∧ a≤U) (hB : L≤b ∧ b≤U)
    (gap : U-L≤H*Q) (hk : 0≤k) (hq : 0≤Q) (fine : k*H≤d) :
    k*(a-b)≤d*Q ∧ k*(b-a)≤d*Q := by
  have e := Int.mul_le_mul_of_nonneg_right fine hq
  rw [Int.mul_assoc] at e
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) hk) e,
    Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) hk) e⟩

-- Put the geometric chord and the real reading in the same
-- rational stock. Squared comparisons avoid a square-root primitive.
theorem chord_in_same_bracket (d Q s t u v : Int)
    (hd : 0<d) (hq : 0<Q) (hs : 0≤s) (hst : s≤t)
    (left : SpeedReceipt d Q s u) (right : SpeedReceipt d Q t v) :
    let A := GeometricShares.circleDen d s
    let B := GeometricShares.circleDen d t
    let N := GeometricShares.sqNorm
      (GeometricShares.diff (GeometricShares.sc B (GeometricShares.circleNum d s))
        (GeometricShares.sc A (GeometricShares.circleNum d t)))
    let lower := (t-s)*v*(A*B)
    let upper := (t-s)*u*(A*B)
    0≤lower ∧ 0≤upper ∧
      lower*lower≤N*((d*Q)*(d*Q)) ∧
      N*((d*Q)*(d*Q))≤upper*upper := by
  dsimp only
  let A := GeometricShares.circleDen d s
  let B := GeometricShares.circleDen d t
  let H := (d+d)*(t-s)
  let W := d*Q
  let N := GeometricShares.sqNorm
      (GeometricShares.diff (GeometricShares.sc B (GeometricShares.circleNum d s))
        (GeometricShares.sc A (GeometricShares.circleNum d t)))
  have hp := GeometricShares.chord_endpoint_bounds d s t hd hs hst
  dsimp only at hp
  change 0<A ∧ A≤B ∧ (H*H)*(A*A)≤N ∧ N≤(H*H)*(B*B) at hp
  have ar : A*u=2*(d*d)*Q := left.2
  have br : B*v=2*(d*d)*Q := right.2
  have z : (t-s)*(2*(d*d)*Q)=H*W := by
    unfold H W
    have d' : d+d=2*d := by omega
    rw [d']
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have u' : (t-s)*u*(A*B)=H*W*B := by
    calc
      _ = (t-s)*(A*u)*B := by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      _ = _ := by rw [ar,z]
  have v' : (t-s)*v*(A*B)=H*W*A := by
    calc
      _ = (t-s)*(B*v)*A := by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      _ = _ := by rw [br,z]
  change 0≤(t-s)*v*(A*B) ∧ 0≤(t-s)*u*(A*B) ∧
    ((t-s)*v*(A*B))*((t-s)*v*(A*B))≤N*(W*W) ∧
    N*(W*W)≤((t-s)*u*(A*B))*((t-s)*u*(A*B))
  rw [u',v']
  have nonneg : 0≤H*W := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
    (Int.mul_nonneg (by omega) (by omega))
  have ws : 0≤W*W := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hd hq)) (Int.le_of_lt (Int.mul_pos hd hq))
  refine ⟨Int.mul_nonneg nonneg (Int.le_of_lt hp.1),
    Int.mul_nonneg nonneg (Int.le_trans (Int.le_of_lt hp.1) hp.2.1),?_,?_⟩
  · simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using
      Int.mul_le_mul_of_nonneg_right hp.2.2.1 ws
  · simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using
      Int.mul_le_mul_of_nonneg_right hp.2.2.2 ws

theorem tag_in_same_bracket (d Q s x t u v y : Int)
    (hd : 0<d) (hs : 0≤s) (hsx : s≤x) (hxt : x≤t)
    (left : SpeedReceipt d Q s u) (right : SpeedReceipt d Q t v)
    (tag : SpeedReceipt d Q x y) : (t-s)*v≤(t-s)*y ∧ (t-s)*y≤(t-s)*u := by
  have e : 0≤t-s := by omega
  exact ⟨Int.mul_le_mul_of_nonneg_left (speed_antitone d Q x t y v hd (by omega) hxt tag right) e,
    Int.mul_le_mul_of_nonneg_left (speed_antitone d Q s x u y hd hs hsx left tag) e⟩

#print axioms chord_in_same_bracket
#print axioms tag_in_same_bracket
#print axioms actual_bracket
#print axioms shared_precision
end QuarterArcBridge

/-!
# A shared rational bracket for the arc and the square

At any supplied finite partition of the quarter-circle parameter interval,
use integer coordinates with positive scale d and give the endpoint and
tag speeds a common positive finite stock Q. A speed receipt is the
cleared rational value of twice reciprocal one-plus-parameter-square.
The last time/first-time ordering of evaluation is irrelevant: the node
index only identifies adjacent endpoints in the partition.

The actual chord lies in the same endpoint bracket as the tagged rational
speed contribution: chord_in_same_bracket checks the physical chord
comparison in squared coordinates using GeometricShares.lean;
tag_in_same_bracket checks the arbitrary-tag comparison. No assumed
calculus, trig operation, angle, or numerical square root enters those
checks. Over nonnegative real lengths the squared comparisons read as
ordinary inequalities.

The gap of the two complete endpoint brackets is at most the largest cell
width times the drop of the speed across the interval. The exact endpoint
drop is one, so the physical gap is at most the physical mesh. The
theorem uses any supplied grid and common stock, not a recursive mesh
generator or synchronized scales across all partitions. Its generic
telescoping finite sum laws do use induction.

For the full mathematical link, compare arbitrary rational tagged grids
on a common refinement. The speed brackets shrink with the physical mesh.
Refining an inscribed chord polygon cannot decrease its length, by the
triangle inequality; therefore the same arbitrarily tight brackets
identify its arc-length supremum. This is the quarter of the circle.
Four copies of the same quarter speed integral give the square's
imaginary period, by reflection and the four quarter-turn receipts of
SquarePeriod.lean. The resulting classical identification needs no
differentiation of a trigonometric function and no assumed pi. The
finite comparisons are kernel checked; the rational cofinal/located-cut
assembly, supremum identification and angle-function derivatives remain
hand or later Lean obligations. No global real completion is claimed.

Stock Lean replay: place this file next to GeometricShares.lean, compile
the latter to a local olean, and include that directory in LEAN_PATH.
-/
