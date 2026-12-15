import FiniteGuardSamplingBoundary1840
set_option autoImplicit false
namespace PellEvenRootGuard
open ModulusZone (Value)
open RationalProgram (Away eval Form)
open RationalProgram.Unsafe (denom)
open MovingWindow (atom)
open PoleFixture (In)

def square : Form := .prod denom denom

theorem positive (x : Value) (h : In (atom 1) (atom 2) x) :
    0 < (eval square x).v := by
  change 0 < (eval denom x).v * (eval denom x).v
  have N := RationalProgram.Unsafe.pointwise x h
  by_cases H : 0 < (eval denom x).v
  · exact Int.mul_pos H H
  · have K : (eval denom x).v < 0 := by omega
    exact Int.mul_pos_of_neg_of_neg K K

theorem fails (n : Int) (p : 0<n) :
    ∃ x, In (atom 1) (atom 2) x ∧ ¬Away n (eval square x) := by
  obtain ⟨x,hx,he⟩ := (PellAudit.both n.toNat).2
  refine ⟨x, (RationalProgram.Unsafe.inner x).mpr (PellLinear.bounded hx), ?_⟩
  intro W
  have v : (eval square x).v = 1 := by
    change (eval denom x).v * (eval denom x).v = 1
    rw [RationalProgram.Unsafe.num,he]
    rfl
  have d : x.d ≤ (eval square x).d := by
    change x.d ≤ (x.d*x.d*1)*(x.d*x.d*1)
    simp only [Int.mul_one]
    have pos : 1 ≤ x.d := by have u := x.pos; omega
    have m : x.d ≤ x.d*x.d := by
      simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right pos (Int.le_of_lt x.pos)
    have mpos : 1 ≤ x.d*x.d := Int.le_trans pos m
    exact Int.le_trans m (by
      simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right mpos (by omega : 0 ≤ x.d*x.d))
  have u := hx.1
  unfold Away at W
  rw [v,Int.mul_one] at W
  rcases W with W|W
  · omega
  · rw [Int.mul_neg,Int.mul_one] at W
    omega

theorem strict_gap :
    (∀ xs : List Value, (∀ x, x∈xs → In (atom 1) (atom 2) x) →
      ∃ n : Int, 0<n ∧ ∀ x, x∈xs → Away n (eval square x)) ∧
    ¬(∃ n : Int, 0<n ∧ ∀ x, In (atom 1) (atom 2) x → Away n (eval square x)) := by
  constructor
  · intro xs H
    obtain ⟨n,p,g⟩ := FiniteGuardSamplingBoundary.finite (xs.map (eval square)) (by
      intro v h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact Int.ne_of_gt (positive x (H x hx)))
    exact ⟨n,p,fun x hx => g _ (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩
  · rintro ⟨n,p,H⟩
    obtain ⟨x,X,N⟩ := fails n p
    exact N (H x X)

#print axioms positive
#print axioms fails
#print axioms strict_gap

/-- Reject the reciprocal for every proposed guard scale and every verification tree. -/
theorem verify_reject (n : Int) (s : RationalProgram.Tree) :
    RationalProgram.verify (atom 1) (atom 2) s (.recip n square) = false := by
  cases E : RationalProgram.verify (atom 1) (atom 2) s (.recip n square) with
  | false => rfl
  | true =>
    obtain ⟨_,p,H⟩ := RationalProgram.sound E
    obtain ⟨x,X,N⟩ := fails n p
    exact False.elim (N (H x X))

#print axioms verify_reject
end PellEvenRootGuard
