import BinaryFamily.Perplex

namespace CauchyBridge

abbrev Axis := Int × Int

/-- Values of the two directional derivatives, supplied as data.
    No analytic differentiability is asserted by this interface. -/
structure Jet where
  alongX : Axis
  alongY : Axis

def Jet.onDirection (d : Jet) (v : Axis) : Axis :=
  (v.1*d.alongX.1+v.2*d.alongY.1,
   v.1*d.alongX.2+v.2*d.alongY.2)

def SplitCR (d : Jet) : Prop := d.alongY = Perplex.passJ d.alongX

def separateNullDirections (d : Jet) : Prop :=
  (Perplex.light (d.onDirection (1,1))).2 = 0 ∧
  (Perplex.light (d.onDirection (1,-1))).1 = 0

/-- The split Cauchy–Riemann relation exactly says the two light channels
    do not feed into each other. This is linear algebra, not a chain rule. -/
theorem splitCR_iff_no_cross_channels (d : Jet) :
    SplitCR d ↔ separateNullDirections d := by
  rcases d with ⟨⟨a,b⟩,⟨c,e⟩⟩
  unfold SplitCR separateNullDirections Jet.onDirection Perplex.passJ Perplex.light
  simp only [Int.one_mul,Int.neg_mul,Prod.mk.injEq]
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := h
    exact ⟨by omega,by omega⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := h
    exact ⟨by omega,by omega⟩

def quarterTurn (v : Axis) : Axis := (-v.2,v.1)
def ComplexCR (d : Jet) : Prop := d.alongY = quarterTurn d.alongX

theorem criteria_really_differ :
    SplitCR ⟨(1,1),(1,1)⟩ ∧ ¬ ComplexCR ⟨(1,1),(1,1)⟩ := by
  change ((1,1) : Axis) = (1,1) ∧ ((1,1) : Axis) ≠ (-1,1)
  decide

/-- The offsets where the split denominator degenerates are exactly two
    lines: one or the other light coordinate is zero. -/
theorem split_norm_zero_iff_lines (z : Axis) :
    Perplex.norm z = 0 ↔ z.1+z.2=0 ∨ z.1-z.2=0 := by
  unfold Perplex.norm Perplex.light
  constructor
  · exact Int.mul_eq_zero.mp
  · rintro (h|h)
    · rw [h,Int.zero_mul]
    · rw [h,Int.mul_zero]

theorem no_split_inverse_on_lines (z : Axis) (h : z.1+z.2=0 ∨ z.1-z.2=0)
    (w : Axis) : Perplex.product z w ≠ (1,0) := by
  intro inv
  have zero := (split_norm_zero_iff_lines z).mpr h
  have hn := Perplex.norm_product z w
  rw [zero,Int.zero_mul,inv] at hn
  exact (by decide : ¬ Perplex.norm (1,0)=0) hn

#print axioms splitCR_iff_no_cross_channels
#print axioms criteria_really_differ
#print axioms split_norm_zero_iff_lines
#print axioms no_split_inverse_on_lines
end CauchyBridge
