import ActualLogDerivative0410
set_option autoImplicit false
namespace CoefficientPole.SignedSecantRecode0415
open RelationalTail (Family Supply Cauchy Below Late lower_cutoff)
open NamedGraph (Agree)
open AnchoredMean (Up)
open CalibrationCharacterization (Ready)
open MetricChart (Close)

private theorem weakUp {X Y : Family} (U : Up X Y) : Below X Y := by
  obtain ⟨k,K,n,N⟩ := U
  intro j J
  refine ⟨n,fun x y X Y P=>?_⟩
  exact Int.not_le_of_gt (RelationalTail.pos K (N x y X Y)) (SignedOrderCore.weak (RelationalTail.pos J P))

theorem up {X Y A B : Family} (SX : Supply X) (SY : Supply Y)
    (H : Up X Y) (E : Agree X A) (F : Agree Y B) : Up A B := by
  have M := AnchoredMean.through SX E.2 (weakUp H) (.inr H)
  exact AnchoredMean.through SY (weakUp M) F.1 (.inl M)

private def CofinalEq (A B : Family) : Prop :=
  ∃ n : Nat, ∀ m, n≤m → ∀ z, Late A m z ↔ Late B m z

private theorem eventAgree {A B : Family} (C : Cauchy B) (E : CofinalEq A B) : Agree A B := by
  obtain ⟨i,I⟩ := E
  constructor
  · intro j J
    obtain ⟨k,K⟩ := C j J
    refine ⟨max i k,fun x y X Y => ?_⟩
    exact K x y (lower_cutoff (Nat.le_max_right _ _) ((I _ (Nat.le_max_left _ _) x).mp X))
      (lower_cutoff (Nat.le_max_right _ _) Y)
  · intro j J
    obtain ⟨k,K⟩ := C j J
    refine ⟨max i k,fun x y X Y => ?_⟩
    exact K x y (lower_cutoff (Nat.le_max_right _ _) X)
      (lower_cutoff (Nat.le_max_right _ _) ((I _ (Nat.le_max_left _ _) y).mp Y))

private theorem signedReady {X F Y G : Family} (RX : Ready X) (RF : Ready F)
    (RY : Ready Y) (RG : Ready G) (XY : Up X Y) :
    Ready (SignedQuotient.rate X F Y G) := by
  have C := PrimitiveCut.cauchy RF.1 RG.1 RX.2 RY.2 RF.2 RG.2 XY
  have S := PrimitiveRate.supply RX.1 RF.1 RY.1 RG.1 XY
  obtain ⟨i,I⟩ := SignedQuotient.positive XY F G
  constructor
  · intro n
    obtain ⟨z,Z⟩ := S (max i n)
    exact ⟨z,lower_cutoff (Nat.le_max_right _ _) ((I _ (Nat.le_max_left _ _) z).mpr Z)⟩
  · intro j J
    obtain ⟨n,N⟩ := C j J
    refine ⟨max i n,fun x y X Y => ?_⟩
    exact N x y (lower_cutoff (Nat.le_max_right _ _) ((I _ (Nat.le_max_left _ _) x).mp X))
      (lower_cutoff (Nat.le_max_right _ _) ((I _ (Nat.le_max_left _ _) y).mp Y))

/-- Replace all four representatives of a signed strict secant. The
    two numerator and two denominator names remain independent. -/
theorem positive {X F Y G A U B V : Family} (RX : Ready X) (RF : Ready F)
    (RY : Ready Y) (RG : Ready G) (RA : Ready A) (RU : Ready U) (RB : Ready B) (RV : Ready V)
    (XY : Up X Y) (XA : Agree X A) (FU : Agree F U) (YB : Agree Y B) (GV : Agree G V) :
    Agree (SignedQuotient.rate X F Y G) (SignedQuotient.rate A U B V) := by
  have AB := up RX.1 RY.1 XY XA YB
  have C1 := PrimitiveCut.cauchy RF.1 RG.1 RX.2 RY.2 RF.2 RG.2 XY
  have C2 := PrimitiveCut.cauchy RU.1 RV.1 RA.2 RB.2 RU.2 RV.2 AB
  have E := PrimitiveRecode.congr RX.1 RY.1 RF.1 RG.1 RX.2 RY.2 RF.2 RG.2 XY XA YB FU GV
  have S1 := PrimitiveRate.supply RX.1 RF.1 RY.1 RG.1 XY
  have S2 := PrimitiveRate.supply RA.1 RU.1 RB.1 RV.1 AB
  have L := eventAgree C1 (SignedQuotient.positive XY F G)
  have R := eventAgree C2 (SignedQuotient.positive AB U V)
  exact NamedGraph.trans S2 (NamedGraph.trans S1 L E) ⟨R.2,R.1⟩

theorem swap {X F Y G : Family} (C : Cauchy (SignedQuotient.rate X F Y G)) :
    Agree (SignedQuotient.rate Y G X F) (SignedQuotient.rate X F Y G) :=
  eventAgree C ⟨0,fun _ _ _ => SignedQuotient.late.trans
    ((show SignedQuotient.rate Y G X F _ _ ↔ SignedQuotient.rate X F Y G _ _ from
      ⟨SignedQuotient.reverse,SignedQuotient.reverse⟩).trans SignedQuotient.late.symm)⟩

theorem either {X F Y G A U B V : Family} (RX : Ready X) (RF : Ready F)
    (RY : Ready Y) (RG : Ready G) (RA : Ready A) (RU : Ready U) (RB : Ready B) (RV : Ready V)
    (XY : Up X Y ∨ Up Y X) (XA : Agree X A) (FU : Agree F U) (YB : Agree Y B) (GV : Agree G V) :
    Agree (SignedQuotient.rate X F Y G) (SignedQuotient.rate A U B V) := by
  rcases XY with L|R
  · exact positive RX RF RY RG RA RU RB RV L XA FU YB GV
  · have E := positive RY RG RX RF RB RV RA RU R YB GV XA FU
    have S1 := signedReady RY RG RX RF R
    have S2 := signedReady RB RV RA RU (up RY.1 RX.1 R YB XA)
    have L := swap S1.2
    have K := swap S2.2
    exact NamedGraph.trans S2.1 (NamedGraph.trans S1.1 L E) ⟨K.2,K.1⟩

#print axioms up
#print axioms positive
#print axioms either
end CoefficientPole.SignedSecantRecode0415
