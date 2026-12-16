import ReciprocalScale0335
set_option autoImplicit false
namespace CoefficientPole.ScaleInvariantReciprocal0335
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open RationalProgram (inv)
local notation "M" => RealLinear.mul

/-- This law says the ordinate scales inversely to mesh width, without
    assuming its formula, derivatives, continuity, or integrability. -/
def invariant (F : Value → Value) : Prop :=
  ∀ c x, 0<c.v → 0<x.v → Same (F x) (M (F (M x c)) c)

def normalized (F : Value → Value) : Prop :=
  ∀ x, 0<x.v → Same (F x) (M (F (atom 1)) (inv x))

private theorem oneLeft (x : Value) : M (atom 1) x = x := by
  cases x with
  | mk v d P =>
    have V : (1:Int)*v=v := Int.one_mul _
    have D : (1:Int)*d=d := Int.one_mul _
    change (⟨1*v,1*d,_⟩ : Value) = ⟨v,d,P⟩
    simp only [V,D,Int.one_mul]

private theorem reassociate (x y z : Value) : Same (M x (M y z)) (M (M x y) z) := by
  simp only [Same,RealLinear.mul,Int.mul_assoc]

private theorem swap (x y : Value) : Same (M x y) (M y x) := by
  simp only [Same,RealLinear.mul,Int.mul_comm]

/-- Exact pointwise classification: reciprocal weight is the unique
    scale-invariant ordinate once the value at one is fixed. -/
theorem characterize (F : Value → Value) : invariant F ↔ normalized F := by
  constructor
  · intro H x X
    have E := H x (atom 1) X (by decide)
    rw [oneLeft x] at E
    have U := CubicTiltFTC.prod E (show Same (inv x) (inv x) from rfl)
    have K : Same (M (M x (F x)) (inv x)) (F x) := by
      rw [ReciprocalOrder0330.invPos X]
      simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    have R := CubicTiltFTC.prod (swap (F x) x) (show Same (inv x) (inv x) from rfl)
    exact same_trans K.symm (same_trans R.symm U.symm)
  · intro H c x C X
    have Y := H (M x c) (Int.mul_pos X C)
    have E := CubicTiltFTC.prod
      (show Same (F (atom 1)) (F (atom 1)) from rfl) (ReciprocalScale0335.scaleMul c x C)
    exact same_trans (H x X) (same_trans E
      (same_trans (reassociate ..) (CubicTiltFTC.prod Y.symm rfl)))

open WindowSlope (area le)
open CutAudit (lt)
open EndpointMotion (add)
open PolynomialAffineCompiler (affine)

def cellInvariant (F : Value → Value) : Prop :=
  ∀ c t u v, 0<c.v → 0<t.v → 0<u.v → lt u v → le u t → le t v →
    Same (area u v (F t))
      (area (affine (atom 0) c u) (affine (atom 0) c v) (F (M t c)))

private theorem cancelArea {u v p q : Value} (H : lt u v)
    (E : Same (area u v p) (area u v q)) : Same p q := by
  have D : 0<AdjacentSplice.delta v u := Int.sub_pos_of_lt H
  have DP : 0<(AdjacentSplice.delta v u)*(v.d*u.d) := Int.mul_pos D (Int.mul_pos v.pos u.pos)
  have K : ((AdjacentSplice.delta v u)*(v.d*u.d))*(p.v*q.d) =
      ((AdjacentSplice.delta v u)*(v.d*u.d))*(q.v*p.d) := by
    simpa only [Same,area,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using E
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt DP) K

theorem cellCharacterize (F : Value → Value) : cellInvariant F ↔ normalized F := by
  rw [←characterize]
  constructor
  · intro H c t C T
    let v := add t (atom 1)
    have LT : lt t v := by
      change t.v*(t.d*1) < (t.v*1+1*t.d)*t.d
      simp only [Int.mul_one,Int.one_mul,Int.add_mul]
      exact Int.lt_add_of_pos_right _ (Int.mul_pos t.pos t.pos)
    exact cancelArea LT (same_trans
      (H c t t v C T T LT (Int.le_refl _) (Int.le_of_lt LT))
      (AffineTaggedTransport.scale_area (atom 0) c t v (F (M t c))).symm)
  · intro H c t u v C T _ _ _ _
    exact same_trans (GaugeReplay.carryArea rfl rfl (H c t C T))
      (AffineTaggedTransport.scale_area (atom 0) c u v (F (M t c)))

#print axioms cellCharacterize
#print axioms characterize
end CoefficientPole.ScaleInvariantReciprocal0335
