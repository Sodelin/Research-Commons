import Init
import Init.Omega
set_option autoImplicit false

namespace RefinementSewing

structure Source where
  width : Nat → Nat → Int
  raw : Nat → Nat → Int
  tiles : ∀ j i, width j i=width (j+1) (2*i)+width (j+1) (2*i+1)

def refine (S : Source) : Nat → Nat → Nat → Int
  | 0,j,i => S.raw j i
  | n+1,j,i => refine S n (j+1) (2*i)+refine S n (j+1) (2*i+1)

def Edge (S : Source) (E : Nat → Int) (j i : Nat) : Prop :=
  -(S.width j i*E j) ≤ S.raw (j+1) (2*i)+S.raw (j+1) (2*i+1)-S.raw j i ∧
    S.raw (j+1) (2*i)+S.raw (j+1) (2*i+1)-S.raw j i ≤ S.width j i*E j

theorem one_level (S : Source) (E : Nat → Int) (edge : ∀ j i, Edge S E j i)
    (n j i : Nat) :
    -(S.width j i*E (j+n))≤refine S (n+1) j i-refine S n j i ∧
      refine S (n+1) j i-refine S n j i≤S.width j i*E (j+n) := by
  induction n generalizing j i with
  | zero => exact edge j i
  | succ n ih =>
    have l := ih (j+1) (2*i)
    have r := ih (j+1) (2*i+1)
    have depth : j+1+n=j+(n+1) := by omega
    rw [depth] at l r
    let d := refine S (n+1) (j+1) (2*i)+refine S (n+1) (j+1) (2*i+1) -
      (refine S n (j+1) (2*i)+refine S n (j+1) (2*i+1))
    change -(S.width j i*E (j+(n+1)))≤d ∧ d≤S.width j i*E (j+(n+1))
    dsimp only [d]
    rw [S.tiles,Int.add_mul]
    omega

def budget (E : Nat → Int) (j : Nat) : Nat → Int
  | 0 => 0
  | n+1 => budget E j n+E (j+n)

theorem any_two_levels (S : Source) (E : Nat → Int) (edge : ∀ j i, Edge S E j i)
    (j i n m : Nat) :
    -(S.width j i*budget E (j+n) m)≤refine S (n+m) j i-refine S n j i ∧
      refine S (n+m) j i-refine S n j i≤S.width j i*budget E (j+n) m := by
  induction m with
  | zero => simp [budget]
  | succ m ih =>
    have z := one_level S E edge (n+m) j i
    rw [←Nat.add_assoc j n m] at z
    change -(S.width j i*(budget E (j+n) m+E (j+n+m)))≤
        refine S (n+m+1) j i-refine S n j i ∧
      refine S (n+m+1) j i-refine S n j i≤
        S.width j i*(budget E (j+n) m+E (j+n+m))
    simp only [Int.mul_add]
    omega

-- A positive width may be cancelled before asking for normalized precision.
theorem relative_precision (S : Source) (E : Nat → Int) (edge : ∀ j i, Edge S E j i)
    (j i n m : Nat) (k U : Int) (hk : 0≤k) (hw : 0≤S.width j i)
    (tail : k*budget E (j+n) m≤U) :
    -(S.width j i*U)≤k*(refine S (n+m) j i-refine S n j i) ∧
      k*(refine S (n+m) j i-refine S n j i)≤S.width j i*U := by
  let W := S.width j i
  let B := budget E (j+n) m
  have h := any_two_levels S E edge j i n m
  change -(W*B)≤_ ∧ _≤W*B at h
  have lo := Int.mul_le_mul_of_nonneg_left h.1 hk
  have hi := Int.mul_le_mul_of_nonneg_left h.2 hk
  have t := Int.mul_le_mul_of_nonneg_left (c:=W) tail hw
  have eq : k*(W*B)=W*(k*B) := by ac_rfl
  rw [Int.mul_neg,eq] at lo
  rw [eq] at hi
  exact ⟨Int.le_trans (Int.neg_le_neg t) lo,Int.le_trans hi t⟩

#print axioms any_two_levels
#print axioms relative_precision
end RefinementSewing
