import Std
namespace ProofBridge1330

/- Counting and determinant arithmetic only. The real homogeneous moment and
directional-derivative bridge is a separate hand proof. -/
def readings (views degree : Nat) : Nat :=
  ((List.range (degree+1)).map (fun j => min (j+1) views)).sum

theorem degree6_scalar_bank : readings 4 6 = 22 ∧ readings 5 6 = 25 ∧
    readings 6 6 = 27 ∧ readings 7 6 = 28 := by decide

theorem sum_snoc (l : List Nat) (v : Nat) :
    (l ++ [v]).sum = l.sum+v := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem one_missing_degree_slot (n : Nat) :
    readings n n + 1 = readings (n+1) n := by
  have old1 : (List.range n).map (fun j => min (j+1) n) =
      (List.range n).map (fun j => j+1) := by
    apply List.map_congr_left
    intro j hj
    exact Nat.min_eq_left (by have := List.mem_range.mp hj; omega)
  have old2 : (List.range n).map (fun j => min (j+1) (n+1)) =
      (List.range n).map (fun j => j+1) := by
    apply List.map_congr_left
    intro j hj
    exact Nat.min_eq_left (by have := List.mem_range.mp hj; omega)
  unfold readings
  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, sum_snoc]
  rw [old1,old2, Nat.min_eq_right (show n≤n+1 by omega), Nat.min_self]
  exact Nat.add_assoc _ _ _

def det (a b : Int × Int) : Int := a.1*b.2-a.2*b.1

theorem det_relation_x (t a b : Int × Int) :
    t.1*det a b = a.1*det t b-b.1*det t a := by
  simp only [det, Int.mul_sub]
  have h₀ : t.1*(a.1*b.2) = a.1*(t.1*b.2) := by ac_rfl
  have h₁ : t.1*(a.2*b.1) = b.1*(t.1*a.2) := by ac_rfl
  have h₂ : a.1*(t.2*b.1) = b.1*(t.2*a.1) := by ac_rfl
  omega
theorem det_relation_y (t a b : Int × Int) :
    t.2*det a b = a.2*det t b-b.2*det t a := by
  simp only [det, Int.mul_sub]
  have h₀ : t.2*(a.1*b.2) = b.2*(t.2*a.1) := by ac_rfl
  have h₁ : t.2*(a.2*b.1) = a.2*(t.2*b.1) := by ac_rfl
  have h₂ : a.2*(t.1*b.2) = b.2*(t.1*a.2) := by ac_rfl
  omega

theorem one_good_candidate (t a b : Int × Int)
    (ht : t.1≠0 ∨ t.2≠0) (hab : det a b≠0) :
    det t a≠0 ∨ det t b≠0 := by
  by_cases ha : det t a=0
  · right
    intro hb
    have hx := det_relation_x t a b
    have hy := det_relation_y t a b
    simp only [ha,hb,Int.mul_zero,Int.sub_self] at hx hy
    rcases ht with ht | ht
    · exact hab ((Int.mul_eq_zero.mp hx).resolve_left ht)
    · exact hab ((Int.mul_eq_zero.mp hy).resolve_left ht)
  · exact Or.inl ha

end ProofBridge1330
#print axioms ProofBridge1330.degree6_scalar_bank
#print axioms ProofBridge1330.one_missing_degree_slot
#print axioms ProofBridge1330.one_good_candidate

