import MasonRosterRemoved1410
set_option autoImplicit false
namespace CoefficientPole.StockRosterSquarefree
open ListDegree (coefficients last_exact)
open StockDerivativeStrip (Trace Result run removedRows)
open StockPowerInventory (Roster)
open StockRosterPeel (peel)
open StockRosterRemoved (Outputs peeledRadicals all_removed)
open MasonStripScale (Rel flip deriv gcd_read)
open StockSquarefree (Squarefree)

theorem squarefree_rel {p q : List Int} (R : Rel p q) (Q : Squarefree q) :
    Squarefree p := by
  let h := IntegerPseudoEuclid.constant_bezout q (ListDegree.diffList q) ((last_exact _ _).mp Q)
  let rev := flip R
  exact (gcd_read rev (deriv rev) (MasonRosterDegrees.base_live h)).symm.trans Q

theorem outputs_squarefree {a b c f : List Int} (len : Nat) (T : Roster a b c f)
    {qs : List (List Int)} (O : Outputs qs (peeledRadicals len T)) :
    ∀ q, q∈qs → Squarefree q := by
  induction len generalizing a b c f qs with
  | zero =>
    cases O
    intro q h
    cases h
  | succ len ih =>
    cases O with
    | cons R rest =>
      intro q h
      cases h with
      | head => exact squarefree_rel R (StockSquarefree.clean_guard
          (MasonInventoryReadout.radicalSquarefree T))
      | tail _ m => exact ih (peel T).roster rest q m

theorem every_emitted {p z a b c f : List Int} {d len : Nat}
    (U : Trace p d z len) (T : Roster a b c f) (R : Rel p a) :
    ∀ q, q∈removedRows U → Squarefree q :=
  outputs_squarefree len T (all_removed (StockRosterTrace.align U T R))

/-- The roster alone supplies the source degree, positive stock, and all
    emitted squarefreeness. No guessed catalog of removed rows is input. -/
theorem run_squarefree {a b c f : List Int} (T : Roster a b c f) :
    ∃ d : Nat, ∃ out : Result a d,
      run a=some ⟨d,out⟩ ∧ ∀ q,q∈removedRows out.trace → Squarefree q := by
  let r := MasonRosterDegrees.read T
  let out := StockDerivativeStrip.build r.original a r.original r.original_exact (Nat.le_refl _)
  refine ⟨r.original,out,?_,every_emitted out.trace T (StockRosterTrace.reflexive a)⟩
  unfold run
  have ex := (last_exact _ _).mpr r.original_exact
  split
  · rename_i e
    cases ex.symm.trans e
  · rename_i n e
    have z := Option.some.inj (e.symm.trans ex)
    cases z
    rfl

#print axioms squarefree_rel
#print axioms every_emitted
#print axioms run_squarefree
end CoefficientPole.StockRosterSquarefree

