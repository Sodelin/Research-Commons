import CompletedQuotientMesh0245
set_option autoImplicit false
namespace CoefficientPole.CompletedIntegratedSeries0245
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Upper Lower)
open NamedGraph (Agree)
open NamedContinuity (Center)
open DerivativeSeriesChart0155 (Chart)
open CompletedQuotientMesh0245 (actual increment)
open CompletedSequenceLimit0155 (name)
open WindowSlope (le)
open SignedOrderCore (positive mulPos)

/-- The coefficientwise integrated series is itself a supplied completed
    name, not just a convergent sequence asserted to have a limit. -/
theorem nameAgree (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (E : ∃ r, Upper U r ∧ Lower V r) :
    let F := fun m => increment p q l k m a b X U V
    Supply (name F) ∧ Cauchy (name F) ∧ Agree (name F) (actual p q l k a b X U V) := by
  intro F
  obtain ⟨S,_,K⟩ := CompletedQuotientMesh0245.complete p q l k O C HU HV E
  have G (m : Nat) : Supply (F m) ∧ Cauchy (F m) := by
    have P := CompletedTaylorCleared0055.evalControl (IntegratedTaylorJet0245.rowControl p q l k m C)
      CompletedTaylorCleared0055.dispControl
    obtain ⟨US,UC⟩ := NamedBivariatePolynomial0030.completion P O C.1 HU
    obtain ⟨VS,VC⟩ := NamedBivariatePolynomial0030.completion P O C.1 HV
    exact ⟨PrimitiveIncrement.supply VS US,PrimitiveIncrement.below VC UC⟩
  have W : CompletedSequenceLimit0155.UniformCauchy F := by
    intro j J
    obtain ⟨d,D⟩ := K _ (mulPos (positive 1) J)
    exact ⟨d,fun m n M N => NamedContinuity.join S (D m M) (NamedContinuity.reverse (D n N))⟩
  exact ⟨CompletedSequenceLimit0155.supply F (fun m => (G m).1) (fun m => (G m).2) W,
    CompletedSequenceLimit0155.cauchy F (fun m => (G m).1),
    CompletedSequenceLimit0155.unique F (fun m => (G m).1) (fun m => (G m).2) W K⟩

#print axioms nameAgree
end CoefficientPole.CompletedIntegratedSeries0245
