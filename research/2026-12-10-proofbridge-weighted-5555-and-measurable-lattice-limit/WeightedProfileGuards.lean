import Std

namespace ProofBridge
/-- Pure counting: if every occupied mixed fibre has at least two labels
and no fibre has more than two except those in the second class, then
that second class costs at least three labels per fibre. -/
theorem packed_fibre_budget (pair other used : Nat)
    (h : 2 * pair + 3 * other ≤ used) :
    3 * (pair + other) ≤ used + pair := by omega

/-- Five occupied mixed fibres among fourteen labels force a two-label fibre,
assuming every other fibre has at least three labels. -/
theorem five_fibres_force_pair (pair other : Nat)
    (hcount : pair + other = 5)
    (hbudget : 2 * pair + 3 * other ≤ 14) : 0 < pair := by
  have h := packed_fibre_budget pair other 14 hbudget
  omega

/-- Seven labels per sign split into common tier slots and unmatched labels;
a single equal opposite pair ensures at most six unmatched labels per sign. -/
theorem common_tier_slot_cap (common unmatched : Nat)
    (hcommon : 0 < common)
    (hcount : common + unmatched = 7) : unmatched ≤ 6 := by omega

/-- If the only unmatched positive and negative tier entries are a single
label apiece, equal mass is incompatible with distinct absolute tier values.
The same common mass is removed from both sides by integer cancellation. -/
theorem one_unmatched_impossible (commonMass plusTier minusTier : Int)
    (hbalance : commonMass + plusTier = commonMass + minusTier)
    (hdistinct : plusTier ≠ minusTier) : False := by
  exact hdistinct (by omega)

/-- Two distinct fibre projections cannot match the same pair of grid centres.
The determinant condition encodes distinct nonparallel linear directions. -/
theorem independent_views_no_repeated_pair
    (a b c d x y : Int)
    (hfirst : a*x + b*y = 0)
    (hsecond : c*x + d*y = 0)
    (hdet : a*d - b*c ≠ 0) : x = 0 ∧ y = 0 := by
  have hxd : (a*d - b*c)*x = 0 := by
    calc
      (a*d - b*c)*x = d*(a*x + b*y) - b*(c*x + d*y) := by
        simp only [Int.sub_mul, Int.mul_add]
        have e1 : (a*d)*x = d*(a*x) := by ac_rfl
        have e2 : (b*c)*x = b*(c*x) := by ac_rfl
        have e3 : d*(b*y) = b*(d*y) := by ac_rfl
        omega
      _ = 0 := by rw [hfirst, hsecond]; simp
  have hyd : (a*d - b*c)*y = 0 := by
    calc
      (a*d - b*c)*y = a*(c*x + d*y) - c*(a*x + b*y) := by
        simp only [Int.sub_mul, Int.mul_add]
        have e1 : (a*d)*y = a*(d*y) := by ac_rfl
        have e2 : (b*c)*y = c*(b*y) := by ac_rfl
        have e3 : a*(c*x) = c*(a*x) := by ac_rfl
        omega
      _ = 0 := by rw [hfirst, hsecond]; simp
  exact ⟨(Int.mul_eq_zero.mp hxd).resolve_left hdet,
    (Int.mul_eq_zero.mp hyd).resolve_left hdet⟩

end ProofBridge
