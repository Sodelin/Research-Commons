import Lean
namespace ProofBridge.Observability

def signedPatchMass : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.2 + signedPatchMass xs

def signedPatchMoment : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.1*x.2 + signedPatchMoment xs

theorem momentPatchBounds (c : Int) (xs : List (Int × Int))
    (hn : ∀ x ∈ xs, 0 ≤ x.2) :
    ((∀ x ∈ xs, c ≤ x.1) → c*signedPatchMass xs ≤ signedPatchMoment xs) ∧
    ((∀ x ∈ xs, x.1 ≤ c) → signedPatchMoment xs ≤ c*signedPatchMass xs) := by
  induction xs with
  | nil => simp [signedPatchMass, signedPatchMoment]
  | cons x rest ih =>
    have hw := hn x (by simp)
    have htail : ∀ y ∈ rest, 0 ≤ y.2 := fun y hy => hn y (List.mem_cons_of_mem x hy)
    have hi := ih htail
    constructor
    · intro h
      have h₁ := Int.mul_le_mul_of_nonneg_right (h x (by simp)) hw
      have h₂ := hi.1 (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [signedPatchMass, signedPatchMoment, Int.mul_add]
      omega
    · intro h
      have h₁ := Int.mul_le_mul_of_nonneg_right (h x (by simp)) hw
      have h₂ := hi.2 (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [signedPatchMass, signedPatchMoment, Int.mul_add]
      omega

theorem oneSidedMomentGap (lo hi : Int) (added removed : List (Int × Int))
    (ha : ∀ x ∈ added, 0 ≤ x.2) (hr : ∀ x ∈ removed, 0 ≤ x.2)
    (haSide : ∀ x ∈ added, lo ≤ x.1) (hrSide : ∀ x ∈ removed, x.1 ≤ hi)
    (hm : signedPatchMass added = signedPatchMass removed) :
    (lo-hi)*signedPatchMass added ≤ signedPatchMoment added - signedPatchMoment removed := by
  have h₁ := (momentPatchBounds lo added ha).1 haSide
  have h₂ := (momentPatchBounds hi removed hr).2 hrSide
  rw [← hm] at h₂
  rw [Int.sub_mul]
  omega

end ProofBridge.Observability
