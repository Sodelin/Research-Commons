import CompletedOffCenterSecant0215
set_option autoImplicit false
namespace CoefficientPole.CofinalMeshAgreement0225
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open SignedOrderCore (mulPos positive)

/-- At each precision every sufficiently late numerical reading has a
    witness at the same cutoff in the target name. Witnesses need not
    agree in representation, nor be the user's chosen endpoint reads. -/
def Tracks (F G : Family) : Prop :=
  ∀ j : Int, 0<j → ∃ i : Nat, ∀ k : Nat, i≤k → ∀ u, Late F k u → ∃ v, Late G k v ∧ Near j u v

theorem close {F G : Family} (CG : Cauchy G) (H : Tracks F G)
    {j : Int} (J : 0<j) : Close j F G := by
  have J2 := mulPos (positive 1) J
  obtain ⟨r,R⟩ := H (2*j) J2
  obtain ⟨s,S⟩ := NamedContinuity.close_of_agree (show Agree G G from ⟨CG,CG⟩) J2
  refine ⟨max r s,fun x y X Y => ?_⟩
  obtain ⟨z,Z,E⟩ := R _ (Nat.le_max_left ..) x X
  exact TubeAtlas.near_join E (S z y (lower_cutoff (Nat.le_max_right ..) Z) (lower_cutoff (Nat.le_max_right ..) Y))

theorem agree {F G : Family} (CG : Cauchy G) (H : Tracks F G) : Agree F G := by
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := close CG H J
  · exact ⟨i,fun x y X Y => (I x y X Y).2⟩
  · exact ⟨i,fun y x Y X => (I x y X Y).1⟩

theorem cauchy {F G : Family} (SG : Supply G) (CG : Cauchy G) (H : Tracks F G) :
    Cauchy F :=
  let A := agree CG H
  (NamedGraph.trans SG A ⟨A.2,A.1⟩).1

#print axioms close
#print axioms agree
#print axioms cauchy
end CoefficientPole.CofinalMeshAgreement0225
