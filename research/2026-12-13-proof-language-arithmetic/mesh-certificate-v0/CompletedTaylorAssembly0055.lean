import CompletedHornerArithmetic0055
set_option autoImplicit false
namespace CoefficientPole.CompletedTaylorAssembly0055
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late)
open NamedGraph (Agree)
open CompletedHornerArithmetic0055 (LateList horner power)
open AdjacentSplice (Same)
local notation "M" => RealLinear.mul

def assembled (D : Family) (cs : List Family) (Q : Family) (k : Nat) : Family :=
  CompletedHornerArithmetic0055.sum
    (horner D cs) (RealLinear.product (power D k) Q)

/-- The observation of a common exact certificate suffices to identify the
    completed result, even though its whole assembled reading family
    allows unrelated late witnesses for every arithmetic operation. -/
theorem independently {P D Q : Family} {cs : List Family} {k : Nat}
    (PS : Supply P) (PC : Cauchy P) (DS : Supply D) (DC : Cauchy D)
    (QS : Supply Q) (QC : Cauchy Q) (CS : ∀ f ∈ cs, Supply f ∧ Cauchy f)
    (cert : ∀ i : Nat, ∃ v h r c, Late P i v ∧ Late D i h ∧ Late Q i r ∧
      LateList i cs c ∧ Same v
        (EndpointMotion.add (FiniteHornerModulus.eval h c) (M (RationalShiftFactor0000.power h k) r))) :
    Supply (assembled D cs Q k) ∧ Cauchy (assembled D cs Q k) ∧ Agree P (assembled D cs Q k) := by
  obtain ⟨HS,HC⟩ := CompletedHornerArithmetic0055.completed DS DC cs CS
  obtain ⟨WS,WC⟩ := CompletedHornerArithmetic0055.powerCompleted DS DC k
  have MS := RealLinear.supply (RealLinear.center _ _) WS QS
  have MC := CompletedHornerArithmetic0055.productCauchy WS QS WC QC
  have AS : Supply (assembled D cs Q k) := JointTailTransfer.supply HS MS
  have AC : Cauchy (assembled D cs Q k) := CompletedHornerArithmetic0055.sumCauchy HC MC
  refine ⟨AS,AC,(RelationalTail.same_iff PS AS PC AC).mpr (JoinAudit.exact_enough PS AS PC AC ?_)⟩
  intro i
  obtain ⟨v,h,r,c,V,H,R,C,E⟩ := cert i
  have HA := CompletedHornerArithmetic0055.witness H cs c C
  have HB := CompletedHornerArithmetic0055.powerWitness H k
  have HR := (RealLinear.center _ _).pack _ _ _ HB R
  exact ⟨v,_,V,⟨i,Nat.le_refl _,_,_,HA,HR,rfl⟩,E⟩

#print axioms independently
end CoefficientPole.CompletedTaylorAssembly0055
