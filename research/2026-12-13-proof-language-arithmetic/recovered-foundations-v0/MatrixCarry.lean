import Init
namespace Family384Carry

abbrev ZVec (d : Nat) := Fin d → Int

structure AdjugateWitness {d : Nat} (M : ZVec d → ZVec d) (D : Int) where
  A : ZVec d → ZVec d
  MA : ∀ x i, M (A x) i = D * x i
  AM : ∀ x i, A (M x) i = D * x i

def divideCoords {d : Nat} (D : Int) (v : ZVec d) : ZVec d :=
  fun i => v i / D

theorem adj_injective {d : Nat} {M : ZVec d → ZVec d} {D : Int}
    (p : AdjugateWitness M D) (hD : D ≠ 0) {x y : ZVec d}
    (h : p.A x = p.A y) : x = y := by
  funext i
  apply Int.eq_of_mul_eq_mul_left hD
  rw [← p.MA x i, ← p.MA y i, h]

theorem carry_check_iff {d : Nat} {M : ZVec d → ZVec d} {D : Int}
    (p : AdjugateWitness M D) (hD : D ≠ 0) (v c : ZVec d) :
    M c = v ↔ ∀ i, p.A v i = D * c i := by
  constructor
  · intro h i
    rw [← h]
    exact p.AM c i
  · intro h
    apply adj_injective p hD
    funext i
    rw [p.AM c i, h i]

theorem reconstruct_carry {d : Nat} {M : ZVec d → ZVec d} {D : Int}
    (p : AdjugateWitness M D) (hD : D ≠ 0) (v : ZVec d)
    (h : ∀ i, D.natAbs ∣ (p.A v i).natAbs) :
    M (divideCoords D (p.A v)) = v := by
  apply (carry_check_iff p hD v _).mpr
  intro i
  have hi := Int.natAbs_dvd_natAbs.mp (h i)
  simpa only [divideCoords, Int.mul_comm] using (Int.ediv_mul_cancel hi).symm

theorem carry_nat_divisibility_iff {d : Nat} {M : ZVec d → ZVec d} {D : Int}
    (p : AdjugateWitness M D) (hD : D ≠ 0) (v : ZVec d) :
    (∃ c, M c = v) ↔ ∀ i, D.natAbs ∣ (p.A v i).natAbs := by
  constructor
  · rintro ⟨c, hc⟩ i
    apply Int.natAbs_dvd_natAbs.mpr
    exact ⟨c i, (carry_check_iff p hD v c).mp hc i⟩
  · intro h
    exact ⟨divideCoords D (p.A v), reconstruct_carry p hD v h⟩

theorem carry_unique {d : Nat} {M : ZVec d → ZVec d} {D : Int}
    (p : AdjugateWitness M D) (hD : D ≠ 0) {v c c' : ZVec d}
    (h : M c = v) (h' : M c' = v) : c = c' := by
  funext i
  apply Int.eq_of_mul_eq_mul_left hD
  rw [← (carry_check_iff p hD v c).mp h i, (carry_check_iff p hD v c').mp h' i]

theorem width_not_from_exact_divisibility (β r₁ r₂ r₃ B : Int) :
    ∃ w c, β ∣ (w - (r₁+r₂+r₃)) ∧
      w = r₁+r₂+r₃+β*c ∧ B < c := by
  refine ⟨r₁+r₂+r₃+β*(B+1), B+1, ?_, rfl, ?_⟩
  · exact ⟨B+1, by omega⟩
  · omega

theorem scalar_width_from_integer_budget {β r₁ r₂ r₃ w c : Int} {B : Nat}
    (hβ : β ≠ 0) (hw : β*c = w-(r₁+r₂+r₃))
    (hB : w.natAbs+r₁.natAbs+r₂.natAbs+r₃.natAbs ≤ β.natAbs * B) :
    c.natAbs ≤ B := by
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr hβ)
  rw [← Int.natAbs_mul, hw]
  have hsub := Int.natAbs_sub_le w (r₁+r₂+r₃)
  have hadd := Int.natAbs_add_le (r₁+r₂) r₃
  have hadd' := Int.natAbs_add_le r₁ r₂
  omega

#print axioms scalar_width_from_integer_budget
#print axioms carry_check_iff
#print axioms carry_nat_divisibility_iff
#print axioms reconstruct_carry
#print axioms carry_unique
#print axioms width_not_from_exact_divisibility

end Family384Carry
