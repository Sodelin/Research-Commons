import TriangleResidual
set_option autoImplicit false
namespace TriangleResidual
open GaussianCleared

-- An oriented cell and its reversal are read against the identical midpoint.
def edgePay (R : Int) (a b u : G) :=
  pay R (add a b) (twice (sub b a)) u

theorem edge_reverse {R : Int} {a b u : G} (h : edgePay R a b u) :
    edgePay R b a (neg u) := by
  unfold edgePay pay at *
  have mid : add b a = add a b := by apply Prod.ext <;> simp [add, Int.add_comm]
  have left : mul (neg u) (add b a) = neg (mul u (add a b)) := by
    rw [mid]
    apply Prod.ext <;> simp only [mul, neg, Int.neg_mul] <;> omega
  rw [left, h]
  apply Prod.ext <;> simp only [mul, twice, add, sub, neg, Int.mul_add, Int.mul_sub] <;> omega

theorem edge_unique {R : Int} {a b u v : G} (h : edgePay R a b u)
    (k : edgePay R a b v) (nz : 0 < normSq (add a b)) : u=v := by
  have eq := h.trans k.symm
  have eq' := congrArg (fun w => mul w (conj (add a b))) eq
  change mul (mul u (add a b)) (conj (add a b)) =
    mul (mul v (add a b)) (conj (add a b)) at eq'
  rw [assoc, assoc, inv_exact] at eq'
  have e₁ := congrArg Prod.fst eq'
  have e₂ := congrArg Prod.snd eq'
  simp only [mul, Int.mul_zero, Int.sub_zero, Int.zero_add] at e₁ e₂
  exact Prod.ext (Int.eq_of_mul_eq_mul_right (by omega) e₁)
    (Int.eq_of_mul_eq_mul_right (by omega) e₂)

theorem any_reverse_is_negative {R : Int} {a b u v : G}
    (h : edgePay R a b u) (k : edgePay R b a v) (nz : 0 < normSq (add b a)) :
    v=neg u := edge_unique k (edge_reverse h) nz

#print axioms edge_reverse
#print axioms any_reverse_is_negative
end TriangleResidual
