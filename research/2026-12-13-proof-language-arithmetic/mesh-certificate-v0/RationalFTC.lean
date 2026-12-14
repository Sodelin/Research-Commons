import TaggedAgreement
import PairArithmetic
set_option autoImplicit false
namespace RationalFTC
open TaggedAgreement
open PairArithmetic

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
  | nil =>
    change -(0*E)≤F off-F off-0 ∧ F off-F off-0≤0*E
    rw [timesComm 0, Int.mul_zero,diag]
    exact ⟨Int.NonNeg.mk 0,Int.NonNeg.mk 0⟩
  | cons c cs ih =>
    obtain ⟨tag,lo₁,hi₁,lo₂,hi₂,rest⟩ := h
    have cell := joinBand ⟨lo₁,hi₁⟩ ⟨lo₂,hi₂⟩
    have cc : Int.ofNat c.2+Int.ofNat (c.1-c.2)=Int.ofNat c.1 :=
      congrArg Int.ofNat (cut tag)
    rw [←distributeLeft,←distributeLeft,cc] at cell
    have sum := joinBand cell (ih (off+c.1) rest)
    rw [←distributeLeft,Nat.add_assoc] at sum
    exact sum

#print axioms cell_telescope
end RationalFTC
