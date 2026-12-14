import GaussianReciprocal
import Init.Omega
set_option autoImplicit false
namespace GaussianCleared
-- A single integer linear witness protects every nonnegative weighted
-- combination of a triangle's pole-relative vertices. No norm, division,
-- or geometric test is performed at the interior point.
theorem triangle_separator (q a b c : G) (s t u d : Int)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : 0 < s+t+u)
    (hd : 0 < d) (ha : d ≤ dot q a) (hb : d ≤ dot q b) (hc : d ≤ dot q c) :
    let p := add (add (scale s a) (scale t b)) (scale u c)
    0 < (d*(s+t+u))*(d*(s+t+u)) ∧
      (d*(s+t+u))*(d*(s+t+u)) ≤ normSq q * normSq p := by
  dsimp only
  have hs' := Int.mul_le_mul_of_nonneg_left ha hs
  have ht' := Int.mul_le_mul_of_nonneg_left hb ht
  have hu' := Int.mul_le_mul_of_nonneg_left hc hu
  have he : dot q (add (add (scale s a) (scale t b)) (scale u c)) =
      s*dot q a+t*dot q b+u*dot q c := by
    simp only [dot,add,scale,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  let p := add (add (scale s a) (scale t b)) (scale u c)
  change 0 < (d*(s+t+u))*(d*(s+t+u)) ∧
      (d*(s+t+u))*(d*(s+t+u)) ≤ normSq q * normSq p
  have hl : d*(s+t+u) ≤ dot q p := by
    change d*(s+t+u) ≤ dot q (add (add (scale s a) (scale t b)) (scale u c))
    rw [he, Int.mul_add, Int.mul_add, Int.mul_comm d s, Int.mul_comm d t, Int.mul_comm d u]
    omega
  have hp := Int.mul_pos hd h
  have h0 := Int.le_of_lt (Int.lt_of_lt_of_le hp hl)
  have h1 := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt hp)
  have h2 := Int.mul_le_mul_of_nonneg_right hl h0
  have hsquare : (d*(s+t+u))*(d*(s+t+u)) ≤ dot q p * dot q p := by
    exact Int.le_trans h1 h2
  have hdet : 0 ≤ det q p * det q p := by
    by_cases hh : 0 ≤ det q p
    · exact Int.mul_nonneg hh hh
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  have heq := lagrange q p
  exact ⟨Int.mul_pos hp hp, by omega⟩

def missesPole (a b : G) : Prop :=
  ∀ s t : Int, 0 ≤ s → 0 ≤ t → 0 < s+t → add (scale s a) (scale t b) ≠ (0,0)
theorem edges_not_interior :
    ∃ a b c : G, missesPole a b ∧ missesPole b c ∧ missesPole c a ∧
      add (add a b) c = (0,0) := by
  refine ⟨(1,0), (0,1), (-1,-1), ?_, ?_, ?_, rfl⟩
  all_goals
    intro s t hs ht h hh
    have e₁ := congrArg Prod.fst hh
    have e₂ := congrArg Prod.snd hh
    simp [add, scale] at e₁ e₂
    omega
#print axioms triangle_separator
#print axioms edges_not_interior
end GaussianCleared
