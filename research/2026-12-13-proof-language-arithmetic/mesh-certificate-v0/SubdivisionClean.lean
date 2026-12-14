import Slit
set_option autoImplicit false
namespace Subdivision
open Slit


-- Exact condition: every mixed-sheet edge among these three uses
-- the same ray side. Same-sheet edges do not constrain the bit.
def compatible (a b : Pt) (k : Int) :=
  (0 ≤ a.2 → b.2 < 0 → (0 < horizontal a b ↔ k = 1)) ∧
  (a.2 < 0 → 0 ≤ b.2 → (0 < horizontal b a ↔ k = 1))

theorem exact_test (a c b : Pt) :
    hit a c + hit c b = hit a b ↔
    ∃ k : Int, (k = 0 ∨ k = 1) ∧ compatible a c k ∧ compatible c b k ∧ compatible a b k := by
  constructor
  · intro e
    suffices (compatible a c 0 ∧ compatible c b 0 ∧ compatible a b 0) ∨
      (compatible a c 1 ∧ compatible c b 1 ∧ compatible a b 1) by
      rcases this with h | h
      · exact ⟨0,.inl rfl,h⟩
      · exact ⟨1,.inr rfl,h⟩
    unfold hit at e
    unfold compatible
    by_cases x : 0 ≤ a.2 <;> by_cases y : 0 ≤ b.2 <;> by_cases z : 0 ≤ c.2 <;>
      simp [show ∀ j : Int, j < 0 ↔ ¬0 ≤ j from fun _ => ⟨Int.not_le_of_gt, Int.lt_of_not_ge⟩, x,y,z] at e ⊢
    all_goals repeat' split at e
    all_goals simp_all
  · rintro ⟨k,h,h1,h2,h3⟩
    unfold compatible at *
    unfold hit
    by_cases x : 0 ≤ a.2 <;> by_cases y : 0 ≤ b.2 <;> by_cases z : 0 ≤ c.2 <;>
      simp [show ∀ j : Int, j < 0 ↔ ¬0 ≤ j from fun _ => ⟨Int.not_le_of_gt, Int.lt_of_not_ge⟩, x,y,z] at h1 h2 h3 ⊢
    all_goals repeat' split
    all_goals simp_all


theorem compatible_of_linear {a b : Pt} {u v : Int}
    (ha : 0 < lin u v a) (hb : 0 < lin u v b) :
    compatible a b (if 0 < u then 1 else 0) := by
  have s : ∀ t : Int, 0 < u*t → (0 < t ↔ (if 0 < u then 1 else 0 : Int) = 1) := by
    intro t h
    split
    next p => exact ⟨fun _ => rfl, fun _ => Int.lt_of_mul_lt_mul_left
      (by simpa only [Int.mul_zero] using h) (Int.le_of_lt p)⟩
    next p =>
      have w : ¬0<t := fun z => p (Int.lt_of_mul_lt_mul_right
        (by simpa only [Int.zero_mul] using h) (Int.le_of_lt z))
      simp [w]
  exact ⟨fun h g => s _ (intercept ha hb h g), fun h g => s _ (intercept hb ha g h)⟩

theorem safe {a c b : Pt} (s : Safe (a,c,b)) :
    hit a c + hit c b = hit a b := by
  obtain ⟨u,v,ha,hc,hb⟩ := s
  exact (exact_test a c b).mpr ⟨if 0<u then 1 else 0,by split; exact .inr rfl; exact .inl rfl,
    compatible_of_linear ha hc, compatible_of_linear hc hb, compatible_of_linear ha hb⟩

theorem cone {a c b : Pt} {r p q : Int} (g : Edge a b)
    (hr : 0<r) (hp : 0≤p) (hq : 0≤q) (nn : 0<p+q)
    (ex : r*c.1=p*a.1+q*b.1) (ey : r*c.2=p*a.2+q*b.2) :
    Edge a c ∧ Edge c b ∧ hit a c + hit c b = hit a b := by
  obtain ⟨u,v,ha,hb⟩ := g
  have e : r*lin u v c = p*lin u v a + q*lin u v b := by
    unfold lin
    rw [Int.mul_add r,Int.mul_left_comm r u,Int.mul_left_comm r v,ex,ey]
    simp only [Int.mul_add,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  have x := Int.mul_le_mul_of_nonneg_left (show 1≤lin u v a by omega) hp
  have y := Int.mul_le_mul_of_nonneg_left (show 1≤lin u v b by omega) hq
  rw [Int.mul_one] at x y
  have h : 0 < lin u v c := Int.lt_of_mul_lt_mul_left
    (show r*0 < r*lin u v c by rw [Int.mul_zero,e]; omega) (Int.le_of_lt hr)
  exact ⟨⟨u,v,ha,h⟩,⟨u,v,h,hb⟩,safe ⟨u,v,ha,h,hb⟩⟩

theorem walls_insufficient :
    let a : Pt := (1,0)
    let c : Pt := (-1,1)
    let b : Pt := (-1,-1)
    Edge a b ∧ Edge a c ∧ Edge c b ∧ hit a c + hit c b ≠ hit a b :=
  ⟨⟨1,-2,by decide,by decide⟩,⟨1,2,by decide,by decide⟩,
    ⟨-1,0,by decide,by decide⟩,by decide⟩

-- Any number of samples, in any order, in a single strict half-plane.
theorem many (x : Nat → Pt) (n : Nat) (u v : Int)
    (h : ∀ i, i ≤ n → 0 < lin u v (x i)) :
    path hit x n = hit (x 0) (x n) := by
  induction n with
  | zero => by_cases z : 0 ≤ (x 0).2 <;> simp [path,hit,z]
  | succ n ih =>
    rw [path, ih (fun i hi => h i (Nat.le.step hi))]
    exact safe ⟨u,v,h 0 (Nat.zero_le _),h n (Nat.le_succ _),h (n+1) (Nat.le_refl _)⟩

-- A literal cut-axis sample on a guarded straight edge.
theorem axis :
    let a : Pt := (1,-1)
    let c : Pt := (1,0)
    let b : Pt := (1,1)
    hit a c = 1 ∧ hit c b = 0 ∧ hit a b = 1 := by decide
#print axioms many
#print axioms axis
#print axioms exact_test
#print axioms safe
#print axioms cone
#print axioms walls_insufficient
end Subdivision
