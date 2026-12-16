import GenericUniformFTC0430
set_option autoImplicit false

namespace CoefficientPole.GenericDerivativeUnique0430
open ModulusZone (Value)
open CutHost (Point less rat)
open RealGrid (guess Tagged)
open MetricChart (Close)
open RelationalTail (Supply lower_cutoff)
open NamedGraph (Agree)
open RealTagTree0420 (Graph)
open ExpUniform0420 (HeightWindow)
open GenericUniformFTC0430 (UniformDerivative secant)

private theorem noSelf (X : Point) : ¬less X X := fun ⟨p,U,L⟩ => X.core.apart p L U

private theorem leftTag {A B : Point} (AB : less A B) : Tagged A A B :=
  ⟨fun _ P => P, fun _ P => CutHost.right.mp (CutHost.trans AB (CutHost.right.mpr P))⟩

private theorem rightTag {A B : Point} (AB : less A B) : Tagged A B B :=
  ⟨fun _ P => CutHost.left.mp (CutHost.trans (CutHost.left.mpr P) AB), fun _ P => P⟩

/-- Nondegenerate closed windows admit arbitrarily small strict
    secants at every point, endpoints included. The construction
    may take a one-sided rational interior seam. -/
theorem secantSupply {l u : Value} {T : Point} {k : Int} (K : 0<k)
    (H : CutAudit.lt l u) (T0 : HeightWindow l u T) :
    ∃ A B : Point, HeightWindow l u A ∧ HeightWindow l u B ∧ less A B ∧
      Close k (guess T) (guess A) ∧ Close k (guess T) (guess B) := by
  have LU := CutHost.embed.mpr H
  rcases CutHost.cotrans LU T with LT|TU
  · obtain ⟨q,r,LQ,QR,RT,_,F⟩ := CompletedMeshSupply0425.collars K LT
    have RR : HeightWindow l u (rat r) :=
      ⟨fun RL => CutHost.asymm RL (CutHost.trans LQ (CutHost.embed.mpr QR)),
       fun UR => T0.2 (CutHost.trans UR RT)⟩
    exact ⟨rat r,T,RR,T0,RT,(RealFineClose0420.ends K RT F (rightTag RT)).1,
      (RealFineClose0420.ends K RT F (rightTag RT)).2⟩
  · obtain ⟨q,r,TQ,QR,RU,F,_⟩ := CompletedMeshSupply0425.collars K TU
    have RR : HeightWindow l u (rat q) :=
      ⟨fun QL => T0.1 (CutHost.trans TQ QL),
       fun UQ => CutHost.asymm UQ (CutHost.trans (CutHost.embed.mpr QR) RU)⟩
    exact ⟨T,rat q,T0,RR,TQ,(RealFineClose0420.ends K TQ F (leftTag TQ)).1,
      (RealFineClose0420.ends K TQ F (leftTag TQ)).2⟩

private theorem supplied (P : Point → Point) {A B : Point} (AB : less A B) :
    Supply (secant P A B) := by
  have H := WindowRate.wide AB
  obtain ⟨n,N⟩ := SignedQuotient.positive H (guess (P A)) (guess (P B))
  intro i
  obtain ⟨z,Z⟩ := PrimitiveRate.supply (RealGrid.supply A) (RealGrid.supply (P A))
    (RealGrid.supply B) (RealGrid.supply (P B)) H (max n i)
  exact ⟨z,lower_cutoff (Nat.le_max_right ..) ((N _ (Nat.le_max_left ..) z).mpr Z)⟩

theorem close {G : Graph} {P : Point → Point} {l u : Value} {T V W : Point}
    (D : UniformDerivative G P l u) (LU : CutAudit.lt l u) (HT : HeightWindow l u T)
    (HV : G T V) (HW : G T W) {j : Int} (J : 0<j) : Close j (guess V) (guess W) := by
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  obtain ⟨m,M,U⟩ := D (2*j) J2
  obtain ⟨A,B,HA,HB,AB,C,D⟩ := secantSupply M LU HT
  exact NamedContinuity.join (supplied P AB) (U T A B V HT HA HB AB HV C D)
    (NamedContinuity.reverse (U T A B W HT HA HB AB HW C D))

/-- A relational derivative on a nondegenerate closed window assigns
    at most one completed ordinate at each covered point. -/
theorem singleValued {G : Graph} {P : Point → Point} {l u : Value} {T V W : Point}
    (D : UniformDerivative G P l u) (LU : CutAudit.lt l u) (HT : HeightWindow l u T)
    (HV : G T V) (HW : G T W) : CutHost.Same V W := by
  have A : Agree (guess V) (guess W) := by
    constructor
    · intro j J
      obtain ⟨n,N⟩ := close D LU HT HV HW J
      exact ⟨n,fun x y X Y => (N x y X Y).2⟩
    · intro j J
      obtain ⟨n,N⟩ := close D LU HT HV HW J
      exact ⟨n,fun y x Y X => (N x y X Y).1⟩
  intro p
  have E := FixedSorted.both (RealGrid.supply V) (RealGrid.supply W) A p
  exact ⟨((RealGrid.tests V p).1.symm.trans E.1).trans (RealGrid.tests W p).1,
    ((RealGrid.tests V p).2.symm.trans E.2).trans (RealGrid.tests W p).2⟩

#print axioms secantSupply
#print axioms singleValued
end CoefficientPole.GenericDerivativeUnique0430
