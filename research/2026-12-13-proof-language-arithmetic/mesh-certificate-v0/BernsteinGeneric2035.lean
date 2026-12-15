import BernsteinCubic2025
set_option autoImplicit false
namespace CoefficientPole.BernsteinGeneric2035

/-- Pascal recurrence for the homogeneous Bernstein basis.
    At degree n only control slots 0 through n are read. -/
def eval (c : Nat → Int) (u v : Int) : Nat → Int
  | 0 => c 0
  | n+1 => u * eval c u v n + v * eval (fun i => c (i+1)) u v n

theorem constant (m u v : Int) (n : Nat) :
    eval (fun _ => m) u v n = m*(u+v)^n := by
  induction n with
  | zero => simp [eval]
  | succ n I =>
    simp only [eval,I,Int.pow_succ,Int.mul_add,Int.add_mul]
    ac_rfl

theorem congr {c d : Nat → Int} (u v : Int) (n : Nat)
    (H : ∀ i, i≤n → c i=d i) :
    eval c u v n = eval d u v n := by
  induction n generalizing c d with
  | zero => exact H 0 (by omega)
  | succ n I =>
    simp only [eval]
    rw [I (fun i h => H i (by omega)),I (fun i h => H (i+1) (by omega))]

theorem monotone {c d : Nat → Int} {u v : Int} (U : 0≤u) (V : 0≤v) (n : Nat)
    (H : ∀ i, i≤n → c i≤d i) :
    eval c u v n ≤ eval d u v n := by
  induction n generalizing c d with
  | zero => exact H 0 (by omega)
  | succ n I =>
    change u*eval c u v n + v*eval (fun i => c (i+1)) u v n ≤
      u*eval d u v n + v*eval (fun i => d (i+1)) u v n
    exact Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left (I (fun i h => H i (by omega))) U)
      (Int.mul_le_mul_of_nonneg_left (I (fun i h => H (i+1) (by omega))) V)

theorem bounded {c : Nat → Int} {lo hi u v : Int} (U : 0≤u) (V : 0≤v) (n : Nat)
    (H : ∀ i, i≤n → lo≤c i ∧ c i≤hi) :
    lo*(u+v)^n ≤ eval c u v n ∧ eval c u v n ≤ hi*(u+v)^n := by
  have L := monotone (c:=fun _ => lo) U V n (fun i h => (H i h).1)
  have R := monotone (d:=fun _ => hi) U V n (fun i h => (H i h).2)
  rw [constant] at L R
  exact ⟨L,R⟩

theorem scale (c : Nat → Int) (s u v : Int) (n : Nat) :
    eval c (s*u) (s*v) n = s^n * eval c u v n := by
  induction n generalizing c with
  | zero => simp [eval]
  | succ n I =>
    simp only [eval,I,Int.pow_succ,Int.mul_add,Int.add_mul]
    ac_rfl

def check (lo hi : Int) (c : Nat → Int) (n : Nat) : Bool :=
  (List.range (n+1)).all (fun i => decide (lo≤c i ∧ c i≤hi))

theorem checked {lo hi u v : Int} {c : Nat → Int} {n : Nat}
    (U : 0≤u) (V : 0≤v) (H : check lo hi c n=true) :
    lo*(u+v)^n ≤ eval c u v n ∧ eval c u v n ≤ hi*(u+v)^n := by
  apply bounded U V n
  intro i h
  have M : i ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  exact of_decide_eq_true ((List.all_eq_true.mp H) _ M)

theorem degreeTwo (c : Nat → Int) (u v : Int) :
    eval c u v 2 = BernsteinMidpoint2005.p (c 0,c 1,c 2) u v := by
  simp only [eval,BernsteinMidpoint2005.p,Int.reduceAdd,Int.mul_add,Int.add_mul]
  ac_rfl

theorem degreeThree (c : Nat → Int) (u v : Int) :
    eval c u v 3 = BernsteinCubic2025.p (c 0,c 1,c 2,c 3) u v := by
  simp only [eval,BernsteinCubic2025.p,BernsteinCubic2025.triple,Int.reduceAdd,Int.mul_add,Int.add_mul]
  ac_rfl

def quartic (i : Nat) : Int := ([16,2,10,2,16] : List Int)[i]?.getD 0
example : check 2 16 quartic 4 = true := by decide
theorem quarticBounds {u v : Int} (U : 0≤u) (V : 0≤v) :
    2*(u+v)^4 ≤ eval quartic u v 4 ∧ eval quartic u v 4 ≤ 16*(u+v)^4 :=
  checked U V (by decide)

#print axioms constant
#print axioms checked
#print axioms scale
#print axioms degreeTwo
#print axioms degreeThree
end CoefficientPole.BernsteinGeneric2035
