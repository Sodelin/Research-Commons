import MasonComputedSeparator1805
set_option autoImplicit false
namespace CoefficientPole.MasonSeparatorVerifier
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr)
open MasonBooleanExpression1750 (run)
open MasonCoefficientBooleanBridge (AtomModel Respects scan_respects)
open MasonComputedSeparator (Verdict audit witness)
open MasonTreeModelCheck (dCheck cCheck)

abbrev Payload := Bool×List Row

/-- Validate the returned or externally supplied finite assignment directly
    on the original expression trees; no normalization, source membership,
    search replay, or arithmetic GCD/LCM run is required of the verifier. -/
def check (M : AtomModel) (A B : Expr) (p : Payload) : Bool :=
  let X := run (MasonComputedSeparator.witness M p.2) A
  let Y := run (MasonComputedSeparator.witness M p.2) B
  if p.1 then X && (!Y) else (!X) && Y

abbrev Direction (M : AtomModel) (A B : Expr) (p : Payload) :=
  if p.1 then run (MasonComputedSeparator.witness M p.2) A=true ∧ run (MasonComputedSeparator.witness M p.2) B=false
  else run (MasonComputedSeparator.witness M p.2) A=false ∧ run (MasonComputedSeparator.witness M p.2) B=true

private theorem not_true {a : Bool} : (!a)=true ↔ a=false := by
  cases a
  · exact ⟨fun _=>rfl,fun _=>rfl⟩
  · constructor
    · intro H; cases H
    · intro H; cases H

theorem check_exact (M : AtomModel) (A B : Expr) (p : Payload) :
    check M A B p=true ↔ Direction M A B p := by
  obtain ⟨s,a⟩ := p
  cases s
  · exact (Bool.and_eq_true_iff).trans ⟨fun ⟨L,R⟩=>⟨not_true.mp L,R⟩,
      fun ⟨L,R⟩=>⟨not_true.mpr L,R⟩⟩
  · exact (Bool.and_eq_true_iff).trans ⟨fun ⟨L,R⟩=>⟨L,not_true.mp R⟩,
      fun ⟨L,R⟩=>⟨L,not_true.mpr R⟩⟩

theorem verdict_accepts {M : AtomModel} {A B : Expr} (V : Verdict M A B)
    {p : Payload} (H : V.payload=some p) : check M A B p=true := by
  cases V with
  | same S => cases H
  | left a I T U V =>
    have E : (true,a)=p := Option.some.inj H
    exact E ▸ (check_exact M A B (true,a)).mpr ⟨U,V⟩
  | right a I T U V =>
    have E : (false,a)=p := Option.some.inj H
    exact E ▸ (check_exact M A B (false,a)).mpr ⟨U,V⟩

theorem rejects_equivalence (M : AtomModel) (A B : Expr) (p : Payload)
    (H : check M A B p=true) : dCheck M A B=false ∧ cCheck M A B=false := by
  have W : dCheck M A B=false := by
    cases E : dCheck M A B with
    | false => rfl
    | true =>
      have F := (MasonTreeModelCheck.dCheck_exact M A B).mp E (MasonComputedSeparator.witness M p.2) (scan_respects M p.2)
      have K := (check_exact M A B p).mp H
      obtain ⟨s,a⟩ := p
      cases s
      · exact False.elim (Bool.noConfusion (K.1.symm.trans (F.trans K.2)))
      · exact False.elim (Bool.noConfusion (K.1.symm.trans (F.trans K.2)))
  exact ⟨W,(MasonTreeModelCheck.auditors M A B).symm.trans W⟩

#print axioms check_exact
#print axioms verdict_accepts
#print axioms rejects_equivalence
end CoefficientPole.MasonSeparatorVerifier
