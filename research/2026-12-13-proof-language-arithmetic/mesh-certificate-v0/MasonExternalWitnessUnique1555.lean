import MasonExternalVerifierClean1555
set_option autoImplicit false
namespace CoefficientPole.MasonExternalVerifierClean
open StockSparseBasis (Entry)
open StockSparsePadding (Slots first_at_least)

theorem slots_unique {n len : Nat} {es : List Entry} (T U : Slots n len es) : T=U := by
  induction T with
  | done n =>
    cases U
    rfl
  | @gap n len es T ih =>
    cases U with
    | gap U => exact congrArg (fun x=>Slots.gap x) (ih U)
    | fill E U =>
      have v := first_at_least T _ (.head _)
      exact False.elim (Nat.not_succ_le_self n v)
  | @fill n len d p es D T ih =>
    cases U with
    | gap U =>
      have v := first_at_least U _ (.head _)
      exact False.elim (Nat.not_succ_le_self n v)
    | fill E U =>
      have e := Nat.succ.inj (Option.some.inj (D.symm.trans E))
      cases e
      exact congrArg (fun t=>Slots.fill D t) (ih U)

theorem extract_returns {n len : Nat} {es : List Entry} (T : Slots n len es) :
    extract n len es=some T := by
  obtain ⟨U,e⟩ := extract_complete T
  exact e.trans (congrArg some (slots_unique U T))

#print axioms slots_unique
#print axioms extract_returns
end CoefficientPole.MasonExternalVerifierClean

