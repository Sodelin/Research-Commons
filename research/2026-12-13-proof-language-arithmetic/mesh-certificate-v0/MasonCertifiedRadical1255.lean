import MasonStockWronskianLive1255
set_option autoImplicit false
namespace CoefficientPole.CertifiedMasonRadical
open IntegerDegree (Degree Bound)
open ListDegree (coefficients)
open GlobalWronskianRow
open StockPolynomialPacking
open StockWronskianNonzero (wronskian_live)

private theorem cancelL (m a b : Nat) (h : m+a≤m+b) : a≤b := by
  induction m with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add] at h
    exact h
  | succ m ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem third (u v d r e : Nat) (pos : 0<u+v)
    (total : e+r=(u+v)+d) (bound : ∀ k,u+v=k+1 → e≤k) : d<r := by
  cases sides : u+v with
  | zero => exact False.elim (Nat.not_lt_zero _ (sides ▸ pos))
  | succ k =>
    have z := Nat.add_le_add_right (bound k sides) r
    rw [total,sides,Nat.succ_add] at z
    exact cancelL k _ _ z

private theorem eq_zero (i j : Nat) (h : i+j=0) : i=0 ∧ j=0 := by
  cases j with
  | zero => exact ⟨h,rfl⟩
  | succ j => exact False.elim (Nat.noConfusion h)

/-- Degree bounds for a general finite nonlinear inventory, given concrete
    local divisibility and scalar Bézout certificates, and its radical
    accounting identity. No nonzero-Wronskian certificate is required. -/
theorem three_degrees (a b c f : List Int) (tr : Tree f)
    (material : Receipts tr (row a b)) (bezout : Bezout a b)
    {i j k e r : Nat}
    (da : Degree (coefficients a) (i+1))
    (db : Degree (coefficients b) j) (dc : Degree (coefficients c) k)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (pieces : TreeDegree tr e) (account : e+r=(i+1)+j+k) :
    i+1<r ∧ j<r ∧ k<r := by
  have nonempty_pair : 0<k+j := by
    apply Nat.pos_of_ne_zero
    intro zj
    obtain ⟨h₁,h₂⟩ := eq_zero k j zj
    have zeroC := h₁ ▸ dc
    have zeroB := h₂ ▸ db
    have s := rel (i+1)
    rw [zeroC.1 _ (Nat.zero_lt_succ i),zeroB.1 _ (Nat.zero_lt_succ i),Int.add_zero] at s
    exact da.2 s.symm
  have ac : 0<(i+1)+k :=
    Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)
  have ab : 0<(i+1)+j :=
    Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)
  obtain ⟨m,nz⟩ := wronskian_live a b bezout da
  have bound (d : Nat) (h : Bound (coefficients (row a b)) d) : e≤d :=
    inventory_budget tr material pieces h nz
  have eq₁ (x : Nat) : coefficients (row c b) x=coefficients (row a b) x :=
    FinitePolynomialPacking.linear_owner rel x
  have eq₂ (x : Nat) : coefficients (row a c) x=coefficients (row a b) x :=
    (coefficient _ _ _).trans (((AdditiveWronskian.triple _ _ _ rel x).1).trans (coefficient _ _ _).symm)
  refine ⟨third k j (i+1) r e nonempty_pair ?_ ?_,
    third (i+1) k j r e ac ?_ ?_, third (i+1) j k r e ab account ?_⟩
  · exact account.trans (by rw [Nat.add_assoc, Nat.add_comm (i+1) (j+k),Nat.add_comm j k])
  · intro l h
    exact bound l (fun x z=>(eq₁ x).symm.trans (SplitDegreeSelection.arbitrary_pair_cap dc.1 db.1 h x z))
  · exact account.trans (Nat.add_right_comm (i+1) j k)
  · intro l h
    exact bound l (fun x z=>(eq₂ x).symm.trans (SplitDegreeSelection.arbitrary_pair_cap da.1 dc.1 h x z))
  · intro l h
    exact bound l (SplitDegreeSelection.arbitrary_pair_cap da.1 db.1 h)

#print axioms three_degrees
end CoefficientPole.CertifiedMasonRadical
