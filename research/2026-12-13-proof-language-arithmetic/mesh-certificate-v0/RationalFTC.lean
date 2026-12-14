import TaggedAgreement
set_option autoImplicit false
namespace RationalFTC
open TaggedAgreement

def nearLinear (F f : Nat → Int) (E : Int) (off : Nat) : List Cell → Prop
  | [] => True
  | c::cs =>
    c.2≤c.1 ∧
    -(Int.ofNat c.2*E) ≤ F (off+c.2)-F off-Int.ofNat c.2*f (off+c.2) ∧
    F (off+c.2)-F off-Int.ofNat c.2*f (off+c.2) ≤ Int.ofNat c.2*E ∧
    -(Int.ofNat (c.1-c.2)*E) ≤ F (off+c.1)-F (off+c.2)-Int.ofNat (c.1-c.2)*f (off+c.2) ∧
    F (off+c.1)-F (off+c.2)-Int.ofNat (c.1-c.2)*f (off+c.2) ≤ Int.ofNat (c.1-c.2)*E ∧
      nearLinear F f E (off+c.1) cs

theorem cell_telescope (F f : Nat → Int) (E : Int) (off : Nat) (cs : List Cell)
    (h : nearLinear F f E off cs) :
   -(Int.ofNat (span cs)*E) ≤ F (off+span cs)-F off-tagged f off cs ∧
    F (off+span cs)-F off-tagged f off cs ≤ Int.ofNat (span cs)*E := by
  induction cs generalizing off with
  | nil => simp [span,tagged]
  | cons c cs ih =>
    obtain ⟨tag,lo₁,hi₁,lo₂,hi₂,rest⟩ := h
    have cc : Int.ofNat c.2+Int.ofNat (c.1-c.2)=Int.ofNat c.1 := by
      rw [←show Int.ofNat (c.2+(c.1-c.2))=Int.ofNat c.2+Int.ofNat (c.1-c.2) from Int.natCast_add _ _]
      congr 1
      omega
    have ce : Int.ofNat c.2*E+Int.ofNat (c.1-c.2)*E=Int.ofNat c.1*E := by
      rw [←Int.add_mul,cc]
    have cf : Int.ofNat c.2*f (off+c.2)+Int.ofNat (c.1-c.2)*f (off+c.2)=
        Int.ofNat c.1*f (off+c.2) := by rw [←Int.add_mul,cc]
    have z := ih (off+c.1) rest
    simp only [span,tagged,←Nat.add_assoc]
    rw [show Int.ofNat (c.1+span cs)=Int.ofNat c.1+Int.ofNat (span cs) from Int.natCast_add _ _]
    simp only [Int.add_mul]
    omega

#print axioms cell_telescope
end RationalFTC
