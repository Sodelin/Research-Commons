import MasonRosterRemoved1410
import MasonStripState1405
set_option autoImplicit false
namespace CoefficientPole.MasonRosterCompiled
open StockDerivativeStrip (Result run build snapshots removedRows)
open StockPowerInventory (Roster)
open StockRosterTrace (peeledDegrees actual_trace read_all)
open StockRosterRemoved (Outputs peeledRadicals all_removed)
open ListDegree (last_exact)
open MasonRosterDegrees (read)

/-- For a certified original roster, the production scanner cannot reject.
The same actual run carries both its complete state-degree readout and
its coefficientwise roster interpretation at every emitted quotient. -/
theorem compiled {p g r h : List Int} (T : Roster p g r h) :
    ∃ z : Result p (read T).original,
      run p = some ⟨(read T).original,z⟩ ∧
      snapshots z.trace = peeledDegrees z.count T ∧
      MasonStripState.readProfile (removedRows z.trace) = some (peeledDegrees z.count T) ∧
      Nonempty (Outputs (removedRows z.trace) (peeledRadicals z.count T)) := by
  let d := read T
  have ex := (last_exact _ _).mpr d.original_exact
  let z := build d.original p d.original d.original_exact (Nat.le_refl _)
  refine ⟨z, ?_, ?_, ?_, ⟨all_removed (actual_trace z.trace T)⟩⟩
  · unfold run
    split
    · rename_i w
      cases ex.symm.trans w
    · rename_i n w
      have nD := Option.some.inj (w.symm.trans ex)
      cases nD
      rfl
  · exact read_all (actual_trace z.trace T)
  · exact (MasonStripState.decode_emitted z.trace).trans (congrArg some (read_all (actual_trace z.trace T)))

#print axioms compiled
end CoefficientPole.MasonRosterCompiled
