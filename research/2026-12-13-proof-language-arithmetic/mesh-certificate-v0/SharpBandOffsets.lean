import Init
import Init.Omega
set_option autoImplicit false

namespace SharpBandOffsets

-- A reading with known room to its left and right endpoints. The
-- witness [l,l+overlap] is contained in both bands; no preferred point
-- or completion is supplied.
def Shared (s q sl su ql qu overlap : Int) : Prop :=
  ∃ l : Int, s-sl≤l ∧ q-ql≤l ∧ l+overlap≤s+su ∧ l+overlap≤q+qu

-- Exact attainability of the raw gap: no better universal offset-only
-- bound is possible. This characterizes certified interval data, not
-- numerical optimality within one particular contour family.
theorem possible_gap (s q sl su ql qu overlap : Int) :
    Shared s q sl su ql qu overlap ↔
      overlap≤sl+su ∧ overlap≤ql+qu ∧
      overlap-(su+ql)≤s-q ∧ s-q≤sl+qu-overlap := by
  unfold Shared
  constructor
  · rintro ⟨l,a,b,c,d⟩
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · rintro ⟨a,b,c,d⟩
    by_cases h : s-sl≤q-ql
    · exact ⟨q-ql,h,Int.le_refl _,by omega,by omega⟩
    · exact ⟨s-sl,Int.le_refl _,by omega,by omega,by omega⟩

-- Both extremes are realizable at arbitrary nonnegative endpoint
-- offsets and any overlap no wider than either original band.
theorem sharp (sl su ql qu overlap : Int)
    (left : overlap≤sl+su) (right : overlap≤ql+qu) :
    Shared (overlap-(su+ql)) 0 sl su ql qu overlap ∧
    Shared (sl+qu-overlap) 0 sl su ql qu overlap := by
  constructor <;> rw [possible_gap] <;> refine ⟨left,right,?_,?_⟩ <;> omega

-- Same-side anchors yield the maximum-width bound; differing anchors
-- require the full offset ledger. This theorem also preserves which
-- side pays which width.
theorem same_lower (s q sw qw δ : Int) (h : Shared s q 0 sw 0 qw δ) :
    δ-sw≤s-q ∧ s-q≤qw-δ := by
  obtain ⟨_,_,lo,hi⟩ := (possible_gap s q 0 sw 0 qw δ).mp h
  exact ⟨by omega,by omega⟩

#print axioms possible_gap
#print axioms sharp
#print axioms same_lower
end SharpBandOffsets
