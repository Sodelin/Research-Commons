import RationalPoleFailure
set_option autoImplicit false
namespace FiniteGuardSamplingBoundary
open ModulusZone (Value)
open RationalProgram (Away eval)
open RationalProgram.Unsafe (denom)
open MovingWindow (atom)
open PoleFixture (In)

/-- Every finite collection of nonzero encodings admits a shared margin. -/
theorem finite (xs : List Value) (h : ∀ v, v ∈ xs → v.v ≠ 0) :
    ∃ n : Int, 0<n ∧ ∀ v, v ∈ xs → Away n v := by
  induction xs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,p,g⟩ := ih (fun v hv => h v (List.mem_cons.mpr (.inr hv)))
    have xn := h x List.mem_cons_self
    refine ⟨n+x.d,by have := x.pos; omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with e|e
    · subst v
      by_cases s : 0<x.v
      · left
        exact Int.le_trans (show x.d≤n+x.d by omega) (by
          simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left (show 1≤x.v by omega) (show 0≤n+x.d by have := x.pos; omega))
      · right
        exact Int.le_trans (show x.d≤n+x.d by omega) (by
          simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left (show 1≤ -x.v by omega) (show 0≤n+x.d by have := x.pos; omega))
    · rcases g v e with L|R
      · left
        have V : 0≤v.v := by
          by_cases W : 0≤v.v
          · exact W
          · have K := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p) (by omega : v.v≤0)
            have := v.pos
            omega
        exact Int.le_trans L (Int.mul_le_mul_of_nonneg_right (by have := x.pos; omega) V)
      · right
        have V : 0≤ -v.v := by
          by_cases W : 0≤ -v.v
          · exact W
          · have K := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p) (by omega : -v.v≤0)
            have := v.pos
            omega
        exact Int.le_trans R (Int.mul_le_mul_of_nonneg_right (by have := x.pos; omega) V)

/-- No finite roster can force the uniform margin of this denominator.
    The roster may be arbitrarily large and chosen after seeing the formula. -/
theorem strict_gap :
    (∀ xs : List Value, (∀ x, x∈xs → In (atom 1) (atom 2) x) →
      ∃ n : Int, 0<n ∧ ∀ x, x∈xs → Away n (eval denom x)) ∧
    ¬(∃ n : Int, 0<n ∧ ∀ x, In (atom 1) (atom 2) x → Away n (eval denom x)) := by
  constructor
  · intro xs H
    obtain ⟨n,p,g⟩ := finite (xs.map (eval denom)) (by
      intro v h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact RationalProgram.Unsafe.pointwise x (H x hx))
    exact ⟨n,p,fun x hx => g _ (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩
  · rintro ⟨n,p,H⟩
    obtain ⟨x,hx,he⟩ := (PellAudit.both n.toNat).2
    have W := H x ((RationalProgram.Unsafe.inner x).mpr (PellLinear.bounded hx))
    unfold Away at W
    rw [RationalProgram.Unsafe.num,he] at W
    change x.d*x.d*1≤n*1 ∨ x.d*x.d*1≤n*(-1) at W
    rw [Int.mul_one,Int.mul_one,Int.mul_neg,Int.mul_one] at W
    have u : n<x.d := by have := hx.1; omega
    have v : x.d≤x.d*x.d := by
      simpa only [Int.one_mul] using
        Int.mul_le_mul_of_nonneg_right (show 1≤x.d by have := x.pos; omega) (Int.le_of_lt x.pos)
    omega
#print axioms finite
#print axioms strict_gap
end FiniteGuardSamplingBoundary
