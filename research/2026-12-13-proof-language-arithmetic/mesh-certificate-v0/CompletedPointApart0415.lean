import ActualExpDerivative0415
set_option autoImplicit false
namespace CoefficientPole.CompletedPointApart0415
open CutHost (Point less)
open MetricChart (Close)
open RealGrid (guess)
open MovingWindow (Near)
open RelationalTail (Sep lower_cutoff)

private theorem double {j : Int} (J : 0<j) : 0<2*j :=
  Int.mul_pos (show (0:Int)<2 by decide) J

private theorem doubleLE {j : Int} (J : 0<j) : j≤2*j := by
  change j≤(1+1)*j
  rw [Int.add_mul,Int.one_mul]
  exact Int.le_add_of_nonneg_right (Int.le_of_lt J)

/-- Positive metric apartness produces one actual oriented rational
    separator for two completed points; this does not assume classical
    trichotomy of completed reals. -/
theorem order {X Y : Point} (H : SignedQuotient.Apart (guess X) (guess Y)) :
    less X Y ∨ less Y X := by
  obtain ⟨j,J,H⟩ := H
  have J2 := double J
  have J4 := double J2
  have J8 := double J4
  have J16 := double J8
  have RX := RealGrid.ready X
  have RY := RealGrid.ready Y
  obtain ⟨i,I⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree (guess X) (guess X) from ⟨RX.2,RX.2⟩) J16
  obtain ⟨k,K⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree (guess Y) (guess Y) from ⟨RY.2,RY.2⟩) J16
  obtain ⟨x,X0⟩ := RX.1 (max i k)
  obtain ⟨y,Y0⟩ := RY.1 (max i k)
  have XI := lower_cutoff (Nat.le_max_left ..) X0
  have YK := lower_cutoff (Nat.le_max_right ..) Y0
  have C : ¬ Near (2*(2*j)) x y := by
    intro P
    apply H
    refine ⟨max i k,fun u v U V => ?_⟩
    have XN := I u x (lower_cutoff (Nat.le_max_left ..) U) XI
    have YN := K y v YK (lower_cutoff (Nat.le_max_right ..) V)
    have E1 := Int.le_trans (doubleLE J2) (Int.le_trans (doubleLE J4) (doubleLE J8))
    have E2 := Int.le_trans (doubleLE J4) (doubleLE J8)
    exact TubeAtlas.near_join (FiniteModulusSum.monotone J2 E1 XN)
      (TubeAtlas.near_join P (FiniteModulusSum.monotone J4 E2 YN))
  by_cases P : x.d*y.d ≤ (2*(2*j))*(y.v*x.d-x.v*y.d)
  · obtain ⟨L,U⟩ := RelationalTail.halve (show Sep (2*(2*j)) x y from P)
    let r := RelationalTail.mid x y
    refine .inl ⟨r,(RealGrid.tests X r).2.mp ⟨_,J16,i,fun u U0 => ?_⟩,
      (RealGrid.tests Y r).1.mp ⟨_,J16,k,fun v V0 => ?_⟩⟩
    · exact (RelationalTail.split L u).resolve_left (I x u XI U0).1
    · exact (RelationalTail.split U v).resolve_right (K v y V0 YK).1
  · by_cases Q : y.d*x.d ≤ (2*(2*j))*(x.v*y.d-y.v*x.d)
    · obtain ⟨L,U⟩ := RelationalTail.halve (show Sep (2*(2*j)) y x from Q)
      let r := RelationalTail.mid y x
      refine .inr ⟨r,(RealGrid.tests Y r).2.mp ⟨_,J16,k,fun v V0 => ?_⟩,
        (RealGrid.tests X r).1.mp ⟨_,J16,i,fun u U0 => ?_⟩⟩
      · exact (RelationalTail.split L v).resolve_left (K y v YK V0).1
      · exact (RelationalTail.split U u).resolve_right (I u x U0 XI).1
    · exact False.elim (C ⟨P,Q⟩)

theorem apartIff {X Y : Point} :
    SignedQuotient.Apart (guess X) (guess Y) ↔ (less X Y ∨ less Y X) := by
  refine ⟨order,?_⟩
  rintro (F|R)
  · obtain ⟨j,J,n,N⟩ := WindowRate.wide F
    refine ⟨j,J,fun ⟨m,M⟩ => ?_⟩
    obtain ⟨x,X0⟩ := RealGrid.supply X (max n m)
    obtain ⟨y,Y0⟩ := RealGrid.supply Y (max n m)
    exact (M x y (lower_cutoff (Nat.le_max_right ..) X0) (lower_cutoff (Nat.le_max_right ..) Y0)).1
      (N x y (lower_cutoff (Nat.le_max_left ..) X0) (lower_cutoff (Nat.le_max_left ..) Y0))
  · obtain ⟨j,J,n,N⟩ := WindowRate.wide R
    refine ⟨j,J,fun ⟨m,M⟩ => ?_⟩
    obtain ⟨x,X0⟩ := RealGrid.supply X (max n m)
    obtain ⟨y,Y0⟩ := RealGrid.supply Y (max n m)
    exact (M x y (lower_cutoff (Nat.le_max_right ..) X0) (lower_cutoff (Nat.le_max_right ..) Y0)).2
      (N y x (lower_cutoff (Nat.le_max_left ..) Y0) (lower_cutoff (Nat.le_max_left ..) X0))

#print axioms apartIff
theorem expDerivative (T : Point) :
    ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ U V,
      SignedQuotient.Apart (guess U) (guess V) →
      Close m (guess T) (guess U) → Close m (guess T) (guess V) →
      Close j (guess (CompletedDeductiveExp0400.exp T)) (ActualExpDerivative0415.secant U V) := by
  intro j J
  obtain ⟨m,M,H⟩ := ActualExpDerivative0415.derivative T j J
  exact ⟨m,M,fun U V E CU CV => H U V (order E) CU CV⟩

#print axioms order
#print axioms expDerivative
end CoefficientPole.CompletedPointApart0415
