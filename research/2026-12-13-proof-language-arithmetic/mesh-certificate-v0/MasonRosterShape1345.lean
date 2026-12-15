import MasonStockProportional1345
import MasonRosterDegrees1345
import MasonStockScale1335
set_option autoImplicit false
namespace CoefficientPole.MasonRosterShape
open StockPowerInventory (Roster certify)
open StockScalarProportionality (CommonShape identify)
open MasonRosterDegrees (read)

def actual_shape {p g r h : List Int} (T : Roster p g r h) : CommonShape p g r :=
  let d := read T
  identify ⟨d.original,d.original_exact.2⟩ d.common_exact (certify T)

theorem nonzero_scales {p g r h : List Int} (T : Roster p g r h) :
    ∃ s t : Int, s≠0 ∧ t≠0 ∧
      ∀ k, ListDegree.coefficients (IntegerRowArithmetic.scale s r) k =
        ListDegree.coefficients (IntegerRowArithmetic.scale t
          (ActualStockGcd.derivativeCommon p).original.q) k := by
  let w := actual_shape T
  refine ⟨w.s*(ActualStockGcd.derivativeCommon p).original.stock,w.t,?_,w.liveT,w.cofactor⟩
  exact IntegerVanishing.product_nonzero w.liveS (ActualStockGcd.derivativeCommon p).original.live

/-- The quotient actually returned by the Euclidean computation is itself
    squarefree for every certified finite squarefree-power roster. -/
theorem computed_quotient_squarefree {p g r h : List Int} (T : Roster p g r h) :
    StockSquarefree.Squarefree (ActualStockGcd.derivativeCommon p).original.q := by
  let d := read T
  let q := (ActualStockGcd.derivativeCommon p).original.q
  obtain ⟨s,t,ns,nt,eq⟩ := nonzero_scales T
  let w := IntegerRowArithmetic.scale s r
  have er : ActualStockScale.Scaled s r w := IntegerRowArithmetic.scale_coeff _ _
  have eq' : ActualStockScale.Scaled t q w := fun k =>
    (eq k).trans (IntegerRowArithmetic.scale_coeff _ _ _)
  have rl : IntegerPseudoEuclid.Live r := ⟨d.reduced,d.reduced_exact.2⟩
  have ql : IntegerPseudoEuclid.Live q :=
    ⟨d.reduced,((ListDegree.last_exact _ _).mp (MasonRosterDegrees.computed_without_degrees T).2.2).2⟩
  have a := ActualStockScale.gcd_scaled ns ns er (ActualStockScale.diff_scaled er) rl
  have b := ActualStockScale.gcd_scaled nt nt eq' (ActualStockScale.diff_scaled eq') ql
  exact b.trans (a.symm.trans (StockSquarefree.clean_guard (MasonInventoryReadout.radicalSquarefree T)))

#print axioms computed_quotient_squarefree
#print axioms actual_shape
#print axioms nonzero_scales
end CoefficientPole.MasonRosterShape
