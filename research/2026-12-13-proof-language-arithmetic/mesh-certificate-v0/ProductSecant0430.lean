import SignedSecantRecode0415
import CofinalSameAgreement0215
import CompletedHornerArithmetic0055
set_option autoImplicit false
namespace CoefficientPole.ProductSecant0430
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff)
open NamedGraph (Agree)
open CalibrationCharacterization (Ready)
open AdjacentSplice (Same same_trans)
open AnchoredMean (Up)
open EndpointMotion (add)
open OrientedCut (neg)
open SymbolicResidual0015 (disp)
open WindowSlope (area)
open RationalProgram (inv)
open PiecewiseMesh (pair)
open CutAudit (lt)
local notation "M" => RealLinear.mul
local notation "P" => RealLinear.product
local notation "R" => SignedQuotient.rate

def divided (x y a b : Value) : Value := M (add b (neg a)) (inv (disp x y))
def assembled (x y a b c d : Value) : Value :=
  add (M (divided x y a b) d) (M a (divided x y c d))

theorem rational (x y a b c d : Value) :
    Same (divided x y (M a c) (M b d)) (assembled x y a b c d) := by
  simp only [divided,assembled,Same,add,AdjacentSplice.plus,neg,RealLinear.mul,
    Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem dispNonzero {x y : Value} (N : ¬Same x y) : (disp x y).v≠0 := by
  intro H
  apply N
  change x.v*y.d=y.v*x.d
  change y.v*x.d+(-x.v)*y.d=0 at H
  rw [Int.neg_mul] at H
  omega

theorem area_exact (x y a b : Value) (N : ¬Same x y) :
    Same (area x y (divided x y a b)) (add b (neg a)) := by
  rw [TernarySecantControl0215.areaEq]
  exact same_trans (by simp [Same,divided,RealLinear.mul,Int.mul_assoc])
    (CancelledHoleAudit2325.cancel_mul_inv (disp x y) (add b (neg a)) (dispNonzero N))

private theorem readyProduct {F G : Family} (SF : Ready F) (SG : Ready G) :
    Ready (P F G) :=
  ⟨RealLinear.supply (RealLinear.center F G) SF.1 SG.1,
    CompletedHornerArithmetic0055.productCauchy SF.1 SG.1 SF.2 SG.2⟩

theorem readyRate {X F Y G : Family} (RX : Ready X) (RF : Ready F)
    (RY : Ready Y) (RG : Ready G) (H : Up X Y ∨ Up Y X) : Ready (R X F Y G) := by
  have pos {U A V B : Family} (RU : Ready U) (RA : Ready A)
      (RV : Ready V) (RB : Ready B) (UV : Up U V) : Ready (R U A V B) := by
    have C := PrimitiveCut.cauchy RA.1 RB.1 RU.2 RV.2 RA.2 RB.2 UV
    have S := PrimitiveRate.supply RU.1 RA.1 RV.1 RB.1 UV
    obtain ⟨i,I⟩ := SignedQuotient.positive UV A B
    constructor
    · intro n
      obtain ⟨z,Z⟩ := S (max i n)
      exact ⟨z,lower_cutoff (Nat.le_max_right ..) ((I _ (Nat.le_max_left ..) z).mpr Z)⟩
    · intro j J
      obtain ⟨n,N⟩ := C j J
      refine ⟨max i n,fun x y X Y => ?_⟩
      exact N x y (lower_cutoff (Nat.le_max_right ..) ((I _ (Nat.le_max_left ..) x).mp X))
        (lower_cutoff (Nat.le_max_right ..) ((I _ (Nat.le_max_left ..) y).mp Y))
  rcases H with H|H
  · exact pos RX RF RY RG H
  have A := pos RY RG RX RF H
  constructor
  · intro n
    obtain ⟨z,Z⟩ := A.1 n
    exact ⟨z,SignedQuotient.late.mpr (SignedQuotient.reverse (SignedQuotient.late.mp Z))⟩
  · intro j J
    obtain ⟨n,N⟩ := A.2 j J
    refine ⟨n,fun x y X Y => ?_⟩
    exact N x y (SignedQuotient.late.mpr (SignedQuotient.reverse (SignedQuotient.late.mp X)))
      (SignedQuotient.late.mpr (SignedQuotient.reverse (SignedQuotient.late.mp Y)))

def rightSide (X Y F₀ F₁ G₀ G₁ : Family) : Family :=
  pair (P (R X F₀ Y F₁) G₁) (P F₀ (R X G₀ Y G₁))

private theorem apartAt {X Y : Family} (H : Up X Y ∨ Up Y X) :
    ∃ i : Nat, ∀ x y, Late X i x → Late Y i y → ¬Same x y := by
  rcases H with ⟨j,J,i,I⟩|⟨j,J,i,I⟩
  · exact ⟨i,fun x y X0 Y0 E => Int.ne_of_lt (RelationalTail.pos J (I x y X0 Y0)) E⟩
  · exact ⟨i,fun x y X0 Y0 E => Int.ne_of_lt (RelationalTail.pos J (I y x Y0 X0)) E.symm⟩

theorem witnesses {X Y A B C D : Family} (SX : RelationalTail.Supply X) (SY : RelationalTail.Supply Y)
    (SA : RelationalTail.Supply A) (SB : RelationalTail.Supply B)
    (SC : RelationalTail.Supply C) (SD : RelationalTail.Supply D) (XY : Up X Y ∨ Up Y X) :
    ∀ n : Nat, ∃ u v, Late (R X (P A C) Y (P B D)) n u ∧
      Late (rightSide X Y A B C D) n v ∧ Same u v := by
  obtain ⟨i,I⟩ := apartAt XY
  intro n
  obtain ⟨x,X0⟩ := SX (max i n)
  obtain ⟨y,Y0⟩ := SY (max i n)
  obtain ⟨a,HA⟩ := SA n
  obtain ⟨b,HB⟩ := SB n
  obtain ⟨c,HC⟩ := SC n
  obtain ⟨d,HD⟩ := SD n
  have N := I x y (lower_cutoff (Nat.le_max_left ..) X0) (lower_cutoff (Nat.le_max_left ..) Y0)
  have Xn := lower_cutoff (Nat.le_max_right ..) X0
  have Yn := lower_cutoff (Nat.le_max_right ..) Y0
  have F0 := (RealLinear.center A C).pack n a c HA HC
  have F1 := (RealLinear.center B D).pack n b d HB HD
  have L : Late (R X (P A C) Y (P B D)) n (divided x y (M a c) (M b d)) :=
    SignedQuotient.late.mpr ⟨x,M a c,y,M b d,Xn,F0,Yn,F1,N,area_exact x y (M a c) (M b d) N⟩
  have RF : Late (R X A Y B) n (divided x y a b) :=
    SignedQuotient.late.mpr ⟨x,a,y,b,Xn,HA,Yn,HB,N,area_exact x y a b N⟩
  have RG : Late (R X C Y D) n (divided x y c d) :=
    SignedQuotient.late.mpr ⟨x,c,y,d,Xn,HC,Yn,HD,N,area_exact x y c d N⟩
  exact ⟨_,_,L,PiecewiseMesh.assemble ((RealLinear.center (R X A Y B) D).pack n _ _ RF HD)
    ((RealLinear.center A (R X C Y D)).pack n _ _ HA RG),rational x y a b c d⟩

/-- An exact identity between separately supplied and completed secant names.
    A genuine strict separation remains a premise for the individual secants;
    no neighborhood-wide inverse-width bound is assumed for the identity. -/
theorem agrees {X Y A B C D : Family}
    (RX : Ready X) (RY : Ready Y) (RA : Ready A) (RB : Ready B)
    (RC : Ready C) (RD : Ready D) (XY : Up X Y ∨ Up Y X) :
    Agree (R X (P A C) Y (P B D)) (rightSide X Y A B C D) := by
  have L := readyRate RX (readyProduct RA RC) RY (readyProduct RB RD) XY
  have R1 := readyProduct (readyRate RX RA RY RB XY) RD
  have R2 := readyProduct RA (readyRate RX RC RY RD XY)
  exact CofinalSameAgreement0215.agree L.2 (PiecewiseMesh.close R1.2 R2.2)
    (witnesses RX.1 RY.1 RA.1 RB.1 RC.1 RD.1 XY)

#print axioms rational
#print axioms agrees
end CoefficientPole.ProductSecant0430

