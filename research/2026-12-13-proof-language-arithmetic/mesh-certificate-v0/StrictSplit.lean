import RayAudit
namespace Bench63
open Slit

theorem altHit : Alt hit := by
  intro a b
  unfold hit
  by_cases ha : 0 ≤ a.2 <;> by_cases hb : 0 ≤ b.2 <;>
    simp [ha,hb] <;> split <;> omega

theorem strict_split_false :
    ¬ (∀ (x : Nat → Pt) (n : Nat), x n=x 0 →
      (∀ i, i<n → Edge (x i) (x (i+1))) →
      ∀ q : Charge, Alt q →
        path q x n - path strictHit x n * period q = pay q (ledger x n)) := by
  intro h
  have g := fun i (hi : i < 3) => (discriminant.2.2.1 i hi).1
  have bad := h tri 3 rfl g hit altHit
  have good := (split_loop (x:=tri) (n:=3) rfl g).2.2 hit altHit
  have eq1 : path strictHit tri 3 = 0 := by decide
  have eq2 : path hit tri 3 = 1 := by decide
  have eq3 : period hit = 1 := unit_hit
  rw [eq1,eq3] at bad
  rw [eq2,eq3] at good
  omega
#print axioms strict_split_false
end Bench63
