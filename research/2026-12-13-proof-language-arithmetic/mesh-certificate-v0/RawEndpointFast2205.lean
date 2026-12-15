import PolynomialDecisionNamed2200
set_option autoImplicit false
namespace CoefficientPole.RawEndpointFast2205
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open AdjacentSplice (Same)
open RationalProgram (eval)
open PolynomialDecisionNamed2200 (NamedRoot)

theorem sides {x y : Value} (A : Same x y) :
    (x.v≤0 ↔ y.v≤0) ∧ (0≤x.v ↔ 0≤y.v) := by
  have E : x.v*y.d=y.v*x.d := A
  have negside {u v : Value} (H : u.v*v.d=v.v*u.d) (L : u.v≤0) : v.v≤0 := by
    apply Int.le_of_mul_le_mul_right _ u.pos
    rw [←H,Int.zero_mul]
    exact Int.mul_nonpos_of_nonpos_of_nonneg L (Int.le_of_lt v.pos)
  have posside {u v : Value} (H : u.v*v.d=v.v*u.d) (L : 0≤u.v) : 0≤v.v := by
    apply Int.le_of_mul_le_mul_right _ u.pos
    rw [←H,Int.zero_mul]
    exact Int.mul_nonneg L (Int.le_of_lt v.pos)
  exact ⟨⟨negside E,negside E.symm⟩,⟨posside E,posside E.symm⟩⟩

def form (p : Row) := QuotientPacket.expression (MasonGuardPacket.coefficients p)

theorem alias (p : Row) (x : Value) : Same (eval (form p) x) (read p x) := by
  unfold form
  rw [QuotientPacket.expression_eval]
  exact MasonGuardPacket.readPacket p x

theorem opposite (p : Row) (a b : Value) (O : le a b)
    (H : ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0)) :
    NamedRoot p a b := by
  have S : RationalProgram.Safe a b (form p) := QuotientPacket.safe _
  have L := sides (alias p a)
  have R := sides (alias p b)
  have B : MasonGridRoot.BoundedRoot a b (eval (form p)) := by
    rcases H with H|H
    · exact MasonGridRoot.increasing S O (L.1.mpr H.1) (R.2.mpr H.2)
    · exact MasonGridRoot.decreasing S O (L.2.mpr H.1) (R.1.mpr H.2)
  obtain ⟨F,C,I,Z⟩ := B
  exact BernsteinBracketNamed2200.constructive p O ⟨F,C,I,MasonGridRoot.recodeZero (alias p) Z⟩

inductive Hit where | left | right | change
deriving Repr, DecidableEq

def probe (p : Row) (a b : Value) (O : le a b) :
    Option {r : Hit // NamedRoot p a b} :=
  if L : (read p a).v=0 then
    some ⟨.left,PolynomialDecisionNamed2200.exactZeroBridge p a b a O ⟨Int.le_refl _,O⟩ L⟩
  else if R : (read p b).v=0 then
    some ⟨.right,PolynomialDecisionNamed2200.exactZeroBridge p a b b O ⟨O,Int.le_refl _⟩ R⟩
  else if H : ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0) then
    some ⟨.change,opposite p a b O H⟩
  else none

def label (p : Row) (a b : Value) (O : le a b) : Option Hit :=
  (probe p a b O).map Subtype.val

theorem exactHit (p : Row) (a b : Value) (O : le a b) :
    (probe p a b O).isSome=true ↔
      ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0) := by
  let P := ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0)
  have leftZero (Z : (read p a).v=0) : P := by
    dsimp only [P]
    rw [Z]
    by_cases R : 0≤(read p b).v
    · exact .inl ⟨by decide,R⟩
    · exact .inr ⟨by decide,Int.le_of_lt (Int.lt_of_not_ge R)⟩
  have rightZero (Z : (read p b).v=0) : P := by
    dsimp only [P]
    rw [Z]
    by_cases L : 0≤(read p a).v
    · exact .inr ⟨L,by decide⟩
    · exact .inl ⟨Int.le_of_lt (Int.lt_of_not_ge L),by decide⟩
  change _ ↔ P
  by_cases L : (read p a).v=0
  · simp [probe,L,leftZero L]
  · by_cases R : (read p b).v=0
    · simp [probe,L,R,rightZero R]
    · have Z : (probe p a b O).isSome=true ↔ P := by
        unfold probe
        rw [dif_neg L,dif_neg R]
        by_cases H : P
        · have F : ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0) := H
          rw [dif_pos F]
          exact ⟨fun _ => H,fun _ => rfl⟩
        · have F : ¬(((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0)) := H
          rw [dif_neg F]
          exact ⟨fun E => Bool.noConfusion E,fun E => False.elim (H E)⟩
      exact Z

#print axioms exactHit

open MovingWindow (atom)
def crossRow : Row := ⟨[-1,2],1,by decide⟩
def leftRow : Row := ⟨[0,1],1,by decide⟩
def touchRow : Row := ⟨[1,-4,4],1,by decide⟩
theorem fixtures :
    label crossRow (atom 0) (atom 1) (by decide)=some .change ∧
    label leftRow (atom 0) (atom 1) (by decide)=some .left ∧
    label touchRow (atom 0) (atom 1) (by decide)=none := by decide

#print axioms opposite
#print axioms probe
#print axioms fixtures
end CoefficientPole.RawEndpointFast2205
