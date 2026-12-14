import PellSquare
import DirectBand
set_option autoImplicit false
namespace PellIntegral
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedGraph (constant Agree)
open MovingWindow (atom)
open PellSquare (integral)
open RealLinear (product)
open PellAudit (Pell)
open SignedOrderCore

theorem supplied : Supply integral :=
  ReadingLevels.supply (RealLinear.valid PellAudit.supply PellAudit.input_cauchy)
    (weak (show CutAudit.lt (atom 0) (atom 1) from positive 0))

theorem exact_value : Agree integral Pell :=
  DirectBand.unit PellAudit.supply PellAudit.input_cauchy

theorem root : Lower integral (atom 0) ∧ Agree (product integral integral) (constant (atom 2)) :=
  (PellSquare.criterion supplied).mp exact_value

theorem irrational (q : Value) : ¬Agree integral (constant q) :=
  fun h => PellLinear.irrational q (NamedGraph.trans supplied ⟨exact_value.2,exact_value.1⟩ h)

theorem cut : CutShape.IsCut integral :=
  CleanCut.cut supplied (NamedGraph.trans PellAudit.supply exact_value ⟨exact_value.2,exact_value.1⟩).1

#print axioms supplied
#print axioms exact_value
#print axioms root
#print axioms irrational
#print axioms cut
end PellIntegral
