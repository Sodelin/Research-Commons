import CofinalError0105
set_option autoImplicit false
namespace CoefficientPole.CofinalSameAgreement0215
open ModulusZone (Value)
open RelationalTail (Family Late Cauchy lower_cutoff)
open AdjacentSplice (Same)
open NamedGraph (Agree)
open MetricChart (Close)
open SignedOrderCore (positive mulPos)

/-- Common exact comparisons need only be available cofinally. The two
    families may otherwise make independent choices of every sample. -/
theorem close {F G : Family} (CF : Cauchy F) (CG : Cauchy G)
    (W : ∀ i, ∃ u v, Late F i u ∧ Late G i v ∧ Same u v)
    {j : Int} (J : 0<j) : Close j F G := by
  have J2 := mulPos (positive 1) J
  have J4 := mulPos (positive 1) J2
  obtain ⟨r,R⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨CF,CF⟩) J2
  obtain ⟨s,S⟩ := NamedContinuity.close_of_agree (show Agree G G from ⟨CG,CG⟩) J4
  obtain ⟨u,v,U,V,E⟩ := W (max r s)
  refine ⟨max r s,fun x y X Y => ?_⟩
  exact TubeAtlas.near_join (R x u (lower_cutoff (Nat.le_max_left r s) X)
    (lower_cutoff (Nat.le_max_left r s) U))
    (TubeAtlas.near_join (CanonicalSecant.same_near J4 E)
      (S v y (lower_cutoff (Nat.le_max_right r s) V) (lower_cutoff (Nat.le_max_right r s) Y)))

theorem agree {F G : Family} (CF : Cauchy F) (CG : Cauchy G)
    (W : ∀ i, ∃ u v, Late F i u ∧ Late G i v ∧ Same u v) : Agree F G := by
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := close CF CG W J
  · exact ⟨i,fun x y X Y => (I x y X Y).2⟩
  · exact ⟨i,fun y x Y X => (I x y X Y).1⟩

#print axioms agree
end CoefficientPole.CofinalSameAgreement0215
