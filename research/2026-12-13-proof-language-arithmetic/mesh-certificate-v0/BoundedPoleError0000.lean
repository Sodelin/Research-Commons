import PoleNormalization0000
import RationalShiftFactor0000
set_option autoImplicit false
namespace CoefficientPole.BoundedPoleError0000
open ModulusZone (Value)
open AdjacentSplice (Same)
open SquarefreeGuardTransfer (mag)
open FiniteIntervalBounds (Bounded)
open FiniteHornerModulus (eval)
open RationalProgram (Away inv)
open WindowOscillation (InWindow)
open FiniteQuotientModulus (Control horner horner_secant guarded_inverse)
open RationalShiftFactor0000 (shifted order quotient power)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
local notation:70 x " ⊗ " y => RealLinear.mul x y

theorem quotientSecantBound (cs bs : List Value) {a b : Value} {k : Int}
    (K : 0<k) (G : ∀ h, InWindow h a b → Away k (eval h bs)) :
    ∃ L : Int, 0<L ∧ ∀ x y, InWindow x a b → InWindow y a b →
      Bounded L (QuotientPacket.divided cs bs x y) := by
  have iv := guarded_inverse bs K G
  have t := ((horner_secant cs).product iv).sum
    ((horner cs).flip.product ((horner_secant bs).product ((iv.product iv.flip).reflect)))
  exact t.bound

private theorem magMul (a b : Int) : mag (a*b)=mag a*mag b := by
  unfold mag
  rw [Int.natAbs_mul]
  exact Int.ofNat_mul _ _

theorem boundMag {x : Value} {L : Int} (B : Bounded L x) : mag x.v≤L*x.d := by
  have A := (RationalProgram.box (x:=x) (m:=L)).mp B
  rcases Int.natAbs_eq x.v with E|E
  · change x.v=mag x.v at E
    exact E ▸ A.2
  · change x.v= -mag x.v at E
    rw [E] at A
    omega

theorem scaledBound {e h s : Value} {L : Int}
    (S : Same e (h ⊗ s)) (B : Bounded L s) :
    mag e.v*h.d≤L*mag h.v*e.d := by
  have E := SquarefreeGuardTransfer.same_mag S
  change mag e.v*(h.d*s.d)=mag (h.v*s.v)*e.d at E
  rw [magMul] at E
  apply Int.le_of_mul_le_mul_right _ s.pos
  rw [Int.mul_assoc,E]
  have A : mag h.v*mag s.v≤mag h.v*(L*s.d) := Int.mul_le_mul_of_nonneg_left (boundMag B) (Int.ofNat_zero_le h.v.natAbs)
  have T := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt e.pos)
  have Z : (mag h.v*(L*s.d))*e.d=(L*mag h.v*e.d)*s.d := by ac_rfl
  rwa [Z] at T

/-- Linear, cross-multiplied error for the normalized quotient on a
    guarded shifted interval about a rational center. -/
theorem checkedRationalError (p q : Row) (r : Value) (n : Nat) (N : order q r=some n)
    {a b : Value} {k : Int} (K : 0<k)
    (G : ∀ h, InWindow h a b → Away k (eval h (quotient q r n)))
    (Z : InWindow (atom 0) a b) :
    ∃ L : Int, 0<L ∧ ∀ h, InWindow h a b → (read q (add r h)).v≠0 →
      let error := add ((power h n) ⊗ (read p (add r h) ⊗ inv (read q (add r h))))
        (neg (QuotientPacket.val (shifted p r) (quotient q r n) (atom 0)))
      mag error.v*h.d≤L*mag h.v*error.d := by
  obtain ⟨L,Lp,C⟩ := quotientSecantBound (shifted p r) (quotient q r n) K G
  refine ⟨L,Lp,fun h H V => ?_⟩
  have A := AdjacentSplice.same_trans (MasonGuardPacket.readPacket p (add r h)).symm
    (HornerRecentering1130.exact_eval r h _).symm
  exact scaledBound
    (PoleNormalization0000.normalizedIncrement (shifted p r) (quotient q r n)
      h _ _ _ A (RationalShiftFactor0000.exact_read q r h n N) V K (G _ Z) (G _ H))
    (C _ _ Z H)

#print axioms quotientSecantBound
#print axioms scaledBound
#print axioms checkedRationalError
end CoefficientPole.BoundedPoleError0000
