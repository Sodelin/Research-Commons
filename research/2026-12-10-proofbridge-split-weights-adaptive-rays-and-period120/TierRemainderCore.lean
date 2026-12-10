import Std
namespace ProofBridge1330

/- Arithmetic skeleton for scoped six-versus-six tier reductions. Incidence,
real projection geometry and field cancellation are handled in the hand proofs. -/

theorem heavy_count_and_split_views
    (h b : Nat) (hh : 1 ≤ h) (hh' : h ≤ 5)
    (hb : 1 ≤ b) (hb' : b ≤ 4)
    (eachHeavy : 4-h ≤ (6-h)/2)
    (totalHeavy : h*(4-h) ≤ b)
    (maxSplit : b ≤ h*((6-h)/2))
    (totalLight : (6-h)*(4-(6-h)) ≤ 2*b)
    (onlyOnePair : h=4 → b≤1) :
    (h=2 ∧ b=4) ∨ (h=3 ∧ b=3) := by
  have casesH : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
  rcases casesH with hk | hk | hk | hk | hk
  · rw [hk] at eachHeavy
    omega
  · rw [hk] at totalHeavy ⊢
    omega
  · rw [hk] at totalHeavy maxSplit ⊢
    omega
  · rw [hk] at totalLight
    have := onlyOnePair hk
    omega
  · rw [hk] at maxSplit
    omega

theorem three_tier_sizes (a b c : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : a+b+c=6) (ha2 : a≠2) (hb2 : b≠2) (hc2 : c≠2) :
    (a=4 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=4 ∧ c=1) ∨
      (a=1 ∧ b=1 ∧ c=4) := by omega

/-- Two scalar atoms with different locations cannot hide both orders 0,1.
This theorem is the integer version of the standard field argument. -/
theorem two_scalar_moments (c₁ c₂ t₁ t₂ : Int)
    (hd : t₁≠t₂) (h₀ : c₁+c₂=0) (h₁ : t₁*c₁+t₂*c₂=0) :
    c₁=0 ∧ c₂=0 := by
  have hc : c₂ = -c₁ := by omega
  rw [hc, Int.mul_neg] at h₁
  have hz : (t₁-t₂)*c₁=0 := by rw [Int.sub_mul]; omega
  have hh : t₁-t₂≠0 := by omega
  have hh' : c₁=0 := (Int.mul_eq_zero.mp hz).resolve_left hh
  exact ⟨hh', by omega⟩

/-- Cleared residual light-pair equations in the cross-matching branch.
The sign, incidence and nonparallel denominator conditions are separate. -/
theorem crossed_residual_guard (u v : Int)
    (f : u*u+u*v-u-2*v=0)
    (g : 2*(u*u)+2*(u*v)-2*u-v=0) :
    v=0 := by omega

theorem parallel_triangle_collapse (x y scale : Int)
    (h₀ : x+y=0) (h₁ : x+scale=1) (h₂ : y+scale=1) :
    x=0 ∧ y=0 ∧ scale=1 := by omega


/-- Polynomial numerator identities behind the rational-coordinate light
pencil first moment. The nonzero determinant guards are checked separately. -/
theorem pencil_light_numerators (u v : Int) :
    u*(u+v-1)-v = (u-1)*(u+v) ∧
    u*v+u+v*v+v = (v+1)*(u+v) ∧
    u*v+u-1-v = (u-1)*(v+1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one]
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.mul_comm v u, Int.one_mul]
    omega
  · simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega


/-- With budget three and no two all-equal role triples, the two sides
must require the triple and double budget types, up to exchange. -/
inductive RoleCount where
  | distinct | double | triple
def minShared : RoleCount → Nat
  | .distinct => 3
  | .double => 2
  | .triple => 1
theorem shared_slot_types (a b : RoleCount)
    (hBudget : minShared a + minShared b ≤ 3)
    (hDisjoint : ¬ (a = .triple ∧ b = .triple)) :
    (a = .triple ∧ b = .double) ∨ (a = .double ∧ b = .triple) := by
  cases a <;> cases b <;> simp_all [minShared]

theorem affine_repeat_forces_zero_slope (x y c d : Int)
    (hxy : x≠y) (he : c*x+d=c*y+d) : c=0 := by
  have hg : c*(x-y)=0 := by rw [Int.mul_sub]; omega
  exact (Int.mul_eq_zero.mp hg).resolve_right (by omega)

end ProofBridge1330
#print axioms ProofBridge1330.heavy_count_and_split_views
#print axioms ProofBridge1330.three_tier_sizes
#print axioms ProofBridge1330.two_scalar_moments
#print axioms ProofBridge1330.crossed_residual_guard
#print axioms ProofBridge1330.parallel_triangle_collapse

#print axioms ProofBridge1330.pencil_light_numerators

#print axioms ProofBridge1330.shared_slot_types
#print axioms ProofBridge1330.affine_repeat_forces_zero_slope

