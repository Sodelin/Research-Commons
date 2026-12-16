import CompletedSequenceLimit0155
import GeometricNames0100
set_option autoImplicit false
namespace CoefficientPole.CompletedSequenceGeometric0155
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open MetricChart (Close)
open MovingWindow (Near)
open NamedGraph (Agree)
open SignedOrderCore (positive mulPos)
open GeometricNames0100 (Error eventualScale closePair)

theorem closeOfCofinal {F G : Family} (CF : Cauchy F) (CG : Cauchy G)
    {j : Int} (J : 0<j) (A : ∀ i, ∃ x y, Late F i x ∧ Late G i y ∧ Near (2*(2*j)) x y) :
    Close j F G := by
  have J2 := mulPos (positive 1) J
  have J4 := mulPos (positive 1) J2
  obtain ⟨r,R⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨CF,CF⟩) J2
  obtain ⟨s,S⟩ := NamedContinuity.close_of_agree (show Agree G G from ⟨CG,CG⟩) J4
  obtain ⟨u,v,U,V,E⟩ := A (max r s)
  exact ⟨max r s,fun x y X Y =>
    TubeAtlas.near_join (R x u (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) U))
      (TubeAtlas.near_join E (S v y (lower_cutoff (Nat.le_max_right ..) V) (lower_cutoff (Nat.le_max_right ..) Y)))⟩

theorem uniform (F : Nat → Family) (C : ∀ i, Cauchy (F i)) {L : Int} (P : 0<L)
    (A : ∀ m n i, m≤n → ∃ x y, Late (F m) i x ∧ Late (F n) i y ∧ Error m L x y) :
    CompletedSequenceLimit0155.UniformCauchy F := by
  intro j J
  have J4 := mulPos (positive 1) (mulPos (positive 1) J)
  obtain ⟨d,D⟩ := eventualScale J4 P
  have E (m n : Nat) (M : d≤m) (Q : m≤n) : Close j (F m) (F n) := by
    apply closeOfCofinal (C m) (C n) J
    intro i
    obtain ⟨x,y,X,Y,T⟩ := A m n i Q
    exact ⟨x,y,X,Y,closePair J4 (D m M) T⟩
  refine ⟨d,fun m n M N => ?_⟩
  by_cases B : m≤n
  · exact E m n M B
  · exact NamedContinuity.reverse (E n m N (Nat.le_of_not_ge B))

#print axioms closeOfCofinal
#print axioms uniform
end CoefficientPole.CompletedSequenceGeometric0155
