import CompletedPoleSeparated0035
import ActualQuotientSingularity2330
set_option autoImplicit false
namespace CoefficientPole.CompletedPoleMagnitude0040
open MasonGeneralRationalABC (Row)
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy)
open NamedContinuity (Center clip join)
open NamedGraph (constant)
open MetricChart (Close)
open NamedRootUniquenessInterface2225 (RootAt)
open RationalReduction2325 (Result residualDen)
open NamedMultiplicity2315 (TailAway)
open RationalProgram (Away)
open MasonGuardRational (read)
open ReducedCompletionAgreement2330 (raw)
open ReducedPoleGrowth2330 (Beyond)

private theorem neq {d : Value} {h : Int} (H : Away h d) : d.v≠0 := by
  intro Z
  unfold Away at H
  rw [Z,Int.neg_zero,Int.mul_zero] at H
  exact Int.not_le_of_gt d.pos (H.elim id id)

theorem rawCauchy (p q : Row) {a b : Value}
    (O : WindowSlope.le a b) {Y : Family} (CY : Center a b Y)
    (G : TailAway q a b Y) : Cauchy (raw p q a b Y) := by
  obtain ⟨d,D,n,N⟩ := G
  let ep := fun x : Value => FiniteHornerModulus.eval x (MasonGuardPacket.coefficients p)
  let eq := fun x : Value => FiniteHornerModulus.eval x (MasonGuardPacket.coefficients q)
  have B : ∀ v, Late (NamedBivariatePolynomial0030.evaluate a b (fun x _ => eq x) Y Y) n v →
      Away d v := by
    rintro _ ⟨j,J,x,_,W,_,C,_,rfl⟩
    exact SquarefreeGuardTransfer.same_away D (MasonGuardPacket.readPacket q x).symm
      (N (read q x) ⟨j,J,x,W,C,rfl⟩)
  obtain ⟨_,A⟩ := NamedBivariateGuard0030.completion O CY CY
    (FiniteQuotientModulus.horner (MasonGuardPacket.coefficients p))
    (FiniteQuotientModulus.horner (MasonGuardPacket.coefficients q)) D ⟨n,B⟩
  intro k K
  obtain ⟨i,I⟩ := A k K
  refine ⟨i,?_⟩
  rintro _ _ ⟨j,J,x,W,C,rfl⟩ ⟨l,L,y,V,E,rfl⟩
  exact I _ _ ⟨j,J,x,x,W,W,C,C,rfl⟩ ⟨l,L,y,y,V,V,E,E,rfl⟩

/-- A completed input needs a guard to be punctured but no shared
    reciprocal margin as it approaches the isolated pole. -/
theorem beyond (p q : Row) (R : Result p q) {a b : Value}
    (O : WindowSlope.le a b) {X : Family} (D : RootAt (residualDen R) a b X)
    (M : Int) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y → TailAway q a b Y →
      Supply (raw p q a b Y) ∧ Cauchy (raw p q a b Y) ∧ ∃ i : Nat, ∀ z, Late (raw p q a b Y) i z → Beyond M z := by
  obtain ⟨k,K,F⟩ := ResidualNumeratorApart2330.simultaneous R O D
  let B := max M 1
  have P : 0<B := Int.lt_of_lt_of_le (by decide) (Int.le_max_right ..)
  obtain ⟨n,N⟩ := F (B*k) (Int.mul_pos P K)
  let m := 2*(Int.ofNat n+1)
  have mP : 0<m := Int.mul_pos (by decide) (SignedOrderCore.positive n)
  obtain ⟨t,T⟩ := SignedOrderCore.oneRep mP
  change m=Int.ofNat t+1 at T
  refine ⟨m,mP,fun Y CY C A => ⟨NamedQuotient.supply O CY _,rawCauchy p q O CY A,?_⟩⟩
  obtain ⟨_,_,s,S⟩ := A
  refine ⟨max t s,?_⟩
  rintro _ ⟨j,J,y,W,H,rfl⟩
  have Tj := Nat.le_trans (Nat.le_max_left t s) J
  have H' : Close m Y (constant y) := clip mP
    (by rw [T]; exact Int.add_le_add_right (Int.ofNat_le.mpr Tj) _) H
  have H'' : Close (Int.ofNat n+1) X (constant y) := join CY.1 C H'
  have V := neq (S (read q y) ⟨j,Nat.le_trans (Nat.le_max_right t s) J,y,W,H,rfl⟩)
  have DN : (read (residualDen R) y).v≠0 := by
    intro Z
    have Z' := (MasonSupportZero.zeroRecode (RationalReduction2325.exactRead R y).2).mpr
      (show (read R.common y).v*(read (residualDen R) y).v=0 by rw [Z,Int.mul_zero])
    exact V Z'
  have U := N n (Nat.le_refl _) y W H''
  have G := ReducedPoleGrowth2330.growth P K U.1 U.2 DN
  have E := AdjacentSplice.same_trans
    (CubicTiltFTC.prod (MasonGuardPacket.readPacket p y) (WindowPacket.inv_same (MasonGuardPacket.readPacket q y)))
    (RationalCancellationRead2330.rawAgreement R y V)
  exact Int.lt_of_le_of_lt
    (Int.mul_le_mul_of_nonneg_right (Int.le_max_left ..) (Int.le_of_lt
      (QuotientPacket.val (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients q) y).pos))
    (RationalCancellationRead2330.magnitudeTransport E G)

theorem separatedBeyond (p q : Row) (R : Result p q) {a b : Value}
    (O : WindowSlope.le a b) {X : Family} (D : RootAt (residualDen R) a b X)
    (I : ∀ Z, RootAt q a b Z → NamedGraph.Agree Z X) (M : Int) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y → IsolatedPoleGuard0035.Apart X Y →
      Supply (raw p q a b Y) ∧ Cauchy (raw p q a b Y) ∧ ∃ i : Nat, ∀ z, Late (raw p q a b Y) i z → Beyond M z := by
  obtain ⟨m,P,E⟩ := beyond p q R O D M
  refine ⟨m,P,fun Y CY C H => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,A⟩ := IsolatedPoleGuard0035.guard q O D.1 CY I H
  exact E Y CY C A

#print axioms rawCauchy
#print axioms beyond
#print axioms separatedBeyond
end CoefficientPole.CompletedPoleMagnitude0040
