import Lean
namespace ProofBridge.ResidueSheets
theorem sheetPeriodDvd (d t n : Nat) (hd : 0 < d) :
    d ∣ n*t ↔ d / d.gcd t ∣ n := by
  let g := d.gcd t
  let q := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hd
  have hgd : g ∣ d := Nat.gcd_dvd_left d t
  have hgt : g ∣ t := Nat.gcd_dvd_right d t
  have hqd : q*g = d := Nat.div_mul_cancel hgd
  change d ∣ n*t ↔ q ∣ n
  constructor
  · intro h
    have hnd : d ∣ n*d := ⟨n, Nat.mul_comm n d⟩
    have hh := Nat.dvd_gcd hnd h
    rw [Nat.gcd_mul_left] at hh
    change d ∣ n*g at hh
    obtain ⟨m, hm⟩ := hh
    refine ⟨m, Nat.eq_of_mul_eq_mul_left hg ?_⟩
    calc
      g*n = n*g := Nat.mul_comm _ _
      _ = d*m := hm
      _ = (q*g)*m := by rw [hqd]
      _ = g*(q*m) := by rw [Nat.mul_comm q g, Nat.mul_assoc]
  · rintro ⟨m, hm⟩
    obtain ⟨w, hw⟩ := hgt
    refine ⟨m*w, ?_⟩
    calc
      n*t = (q*m)*(g*w) := by rw [hm, hw]
      _ = (q*g)*(m*w) := by ac_rfl
      _ = d*(m*w) := by rw [hqd]

theorem sheetDifference (d t i j : Nat) (hd : 0 < d) (hij : i ≤ j) :
    i*t % d = j*t % d ↔ d/d.gcd t ∣ j-i := by
  rw [← sheetPeriodDvd d t (j-i) hd]
  constructor
  · intro hm
    have hI := Nat.mod_add_div (i*t) d
    have hJ := Nat.mod_add_div (j*t) d
    refine ⟨j*t/d-i*t/d, ?_⟩
    rw [Nat.sub_mul, Nat.mul_sub]
    omega
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    have he : j*t = i*t+(j-i)*t := by
      rw [Nat.sub_mul]
      have hh := Nat.mul_le_mul_right t hij
      omega
    calc
      i*t % d = (i*t % d + (j-i)*t % d) % d := by simp [hz]
      _ = (i*t+(j-i)*t) % d := (Nat.add_mod _ _ _).symm
      _ = j*t % d := by rw [← he]

theorem distinctSheet (d t i j : Nat) (hd : 0 < d)
    (hl : i < j) (hJ : j < d/d.gcd t) :
    i*t % d ≠ j*t % d := by
  intro he
  have h := (sheetDifference d t i j hd (by omega)).mp he
  have hh := Nat.le_of_dvd (by omega : 0 < j-i) h
  omega
end ProofBridge.ResidueSheets
#print axioms ProofBridge.ResidueSheets.sheetPeriodDvd
#print axioms ProofBridge.ResidueSheets.distinctSheet
namespace ProofBridge.ResidueSheets

theorem signedSheetPeriodDvd (d t : Nat) (n : Int) (hd : 0 < d) :
    (d : Int) ∣ n*(t : Int) ↔ (d / d.gcd t : Nat) ∣ n.natAbs := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul]
  simp only [Int.natAbs_ofNat]
  exact sheetPeriodDvd d t n.natAbs hd

theorem profileSheetNecessity (d t : Nat) (c₁ c₂ ct : Int) (hd : 0 < d)
    (hWeight : (d : Int)*c₁ + (2*(d : Int))*c₂ + (t : Int)*ct = 0) :
    d/d.gcd t ∣ ct.natAbs := by
  apply (signedSheetPeriodDvd d t ct hd).mp
  refine ⟨-(c₁+2*c₂), ?_⟩
  rw [Int.mul_neg, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (d : Int) 2,
    Int.mul_comm ct (t : Int)]
  omega

end ProofBridge.ResidueSheets
#print axioms ProofBridge.ResidueSheets.profileSheetNecessity