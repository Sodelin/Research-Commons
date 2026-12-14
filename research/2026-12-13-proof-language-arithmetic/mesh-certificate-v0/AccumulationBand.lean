import RationalFTC
set_option autoImplicit false
namespace RationalFTC
open TaggedAgreement

theorem tagged_band (f : Nat → Int) (center E : Int) (off cap : Nat)
    (p : List Cell) (h : valid cap p)
    (band : ∀ x, off≤x → x≤off+span p → center-E≤f x ∧ f x≤center+E) :
    -(Int.ofNat (span p)*E) ≤ tagged f off p-Int.ofNat (span p)*center ∧
    tagged f off p-Int.ofNat (span p)*center ≤ Int.ofNat (span p)*E := by
  induction p generalizing off with
  | nil => simp [span,tagged]
  | cons c p ih =>
    obtain ⟨hp,hw,hp'⟩ := h
    have main := band (off+c.2) (Nat.le_add_right _ _) (by simp only [span]; omega)
    have tail := ih (off+c.1) hp' (fun x l r =>
      band x (by omega) (by simp only [span]; omega))
    have lo := Int.mul_le_mul_of_nonneg_left (c := Int.ofNat c.1) main.1 (Int.ofNat_zero_le _)
    have hi := Int.mul_le_mul_of_nonneg_left (c := Int.ofNat c.1) main.2 (Int.ofNat_zero_le _)
    rw [Int.mul_sub] at lo
    rw [Int.mul_add] at hi
    simp only [span,tagged]
    rw [show Int.ofNat (c.1+span p)=Int.ofNat c.1+Int.ofNat (span p) from Int.natCast_add _ _]
    simp only [Int.add_mul]
    constructor <;> omega

theorem both_orientations (f : Nat → Int) (center E : Int) (off cap : Nat)
    (p : List Cell) (h : valid cap p)
    (band : ∀ x, off≤x → x≤off+span p → center-E≤f x ∧ f x≤center+E) :
    -(Int.ofNat (span p)*E) ≤ -tagged f off p + Int.ofNat (span p)*center ∧
    -tagged f off p + Int.ofNat (span p)*center ≤ Int.ofNat (span p)*E := by
  have a := tagged_band f center E off cap p h band
  constructor <;> omega

#print axioms tagged_band
#print axioms both_orientations
end RationalFTC
