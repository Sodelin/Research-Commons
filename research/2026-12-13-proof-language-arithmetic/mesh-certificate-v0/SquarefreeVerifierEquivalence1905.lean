import SquarefreeGuardTransfer1900
set_option autoImplicit false
namespace SquarefreeVerifierEquivalence
open ModulusZone (Value)
open WindowSlope (le)
open FiniteHornerModulus (eval)
open WindowOscillation (InWindow)
open RationalProgram (Away)
open AdjacentSplice (Same)
open RealLinear (mul)
open SquarefreeGuardTransfer
open SignedOrderCore

def Checked (cs : List Value) (a b : Value) :=
  ∃ (n : Int) (s : RationalProgram.Tree),
    RationalProgram.verify a b s (.recip n (QuotientPacket.expression cs)) = true

theorem checked_power {a b : Value} (ab : le a b) (ss qs hs : List Value) (d : Nat)
    (identity : ∀ x, InWindow x a b → Same (power (eval x ss) d)
      (mul (eval x qs) (eval x hs))) :
    Checked ss a b → Checked qs a b := by
  intro check
  obtain ⟨n,p,g⟩ := (QuotientPacket.guard_iff ss ab).mpr check
  obtain ⟨M,hM,W⟩ := CubicTiltFTC.major a b
  exact SquarefreeGuardTransfer.checked ab qs (fun x => eval x ss) (fun x => eval x hs)
    p (FiniteHornerModulus.enclosure_pos hM hs) d g
    (fun x hx => FiniteHornerModulus.encloses hM (W x hx) hs) identity

/-- Given evaluated divisibility in both directions, the two reciprocal
    verification problems are equivalent. Multiplier bounds are derived
    from coefficients and endpoints and need not be supplied. -/
theorem iff_checked {a b : Value} (ab : le a b) (ss qs hs ks : List Value) (d : Nat)
    (upper : ∀ x, InWindow x a b → Same (power (eval x ss) d)
      (mul (eval x qs) (eval x hs)))
    (lower : ∀ x, InWindow x a b → Same (power (eval x qs) 1)
      (mul (eval x ss) (eval x ks))) :
    Checked ss a b ↔ Checked qs a b :=
  ⟨checked_power ab ss qs hs d upper,checked_power ab qs ss ks 1 lower⟩

#print axioms checked_power
#print axioms iff_checked
end SquarefreeVerifierEquivalence
