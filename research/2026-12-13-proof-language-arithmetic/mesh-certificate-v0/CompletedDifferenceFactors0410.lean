import ExponentialProduct0405
import CofinalSameAgreement0215
set_option autoImplicit false
namespace CoefficientPole.CompletedDifferenceFactors0410
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree)
open CalibrationCharacterization (Ready)
open PrimitiveIncrement (difference)
open RealLinear (product)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)

theorem rational (x y z : Value) :
    Same (add (RealLinear.mul x y) (neg (RealLinear.mul x z)))
      (RealLinear.mul x (add y (neg z))) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,neg,
    Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg]
  ac_rfl

private theorem pr {A B : Family} (X : Ready A) (Y : Ready B) : Ready (product A B) :=
  ⟨RealLinear.supply (RealLinear.center _ _) X.1 Y.1,
    CompletedHornerArithmetic0055.productCauchy X.1 Y.1 X.2 Y.2⟩

private theorem dr {A B : Family} (X : Ready A) (Y : Ready B) : Ready (difference A B) :=
  ⟨PrimitiveIncrement.supply X.1 Y.1,PrimitiveIncrement.below X.2 Y.2⟩

/-- Coherent exact witnesses give the full semantic factorization even
    though the two occurrences of X in a difference may generally be
    sampled independently. -/
theorem factor {X Y Z : Family} (SX : Ready X) (SY : Ready Y) (SZ : Ready Z) :
    Agree (difference (product X Y) (product X Z)) (product X (difference Y Z)) := by
  apply CofinalSameAgreement0215.agree (dr (pr SX SY) (pr SX SZ)).2 (pr SX (dr SY SZ)).2
  intro n
  obtain ⟨x,XP⟩ := SX.1 n
  obtain ⟨y,YP⟩ := SY.1 n
  obtain ⟨z,ZP⟩ := SZ.1 n
  exact ⟨_,_,PrimitiveIncrement.late.mpr ⟨_,_,(RealLinear.center _ _).pack n x y XP YP,
    (RealLinear.center _ _).pack n x z XP ZP,rfl⟩,
    (RealLinear.center _ _).pack n x _ XP (PrimitiveIncrement.late.mpr ⟨y,z,YP,ZP,rfl⟩),
    rational x y z⟩

#print axioms rational
#print axioms factor
end CoefficientPole.CompletedDifferenceFactors0410
