import QuadraticChange0305
import MonotoneMeshImage0305
import NonlinearTaggedPush0305
set_option autoImplicit false
namespace CoefficientPole.QuadraticChangeWindow0305
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open CutAudit (lt)
open EndpointMotion (add)
open AdjacentSplice (Same)
open PolynomialAffineCompiler (affine)
open QuadraticChange0305 (change secant jacobian)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
local notation "M" => RealLinear.mul

theorem same (r s c : Value) {x y : Value} (H : Same x y) :
    Same (change r s c x) (change r s c y) :=
  carryAdd (carryAdd rfl (prod H rfl)) (prod (prod H H) rfl)

private theorem monotoneSec {s c x y u v : Value} (C : 0≤c.v)
    (X : le x u) (Y : le y v) : le (secant s c x y) (secant s c u v) := by
  have H : le (add x y) (add u v) := Spike.Stack.transV
    (by simpa only [Spike.Stack.symV x y,Spike.Stack.symV u y] using Spike.Stack.monotone y X)
    (Spike.Stack.monotone u Y)
  apply Spike.Stack.monotone s
  have K := Int.mul_le_mul_of_nonneg_right H (Int.mul_nonneg C (Int.le_of_lt c.pos))
  simpa only [le,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using K

private theorem antitoneSec {s c x y u v : Value} (C : c.v≤0)
    (X : le x u) (Y : le y v) : le (secant s c u v) (secant s c x y) := by
  have H : le (add x y) (add u v) := Spike.Stack.transV
    (by simpa only [Spike.Stack.symV x y,Spike.Stack.symV u y] using Spike.Stack.monotone y X)
    (Spike.Stack.monotone u Y)
  apply Spike.Stack.monotone s
  have K := Int.mul_le_mul_of_nonpos_right H (Int.mul_nonpos_of_nonpos_of_nonneg C (Int.le_of_lt c.pos))
  simpa only [le,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using K

theorem secantBand {s c a b x y : Value} (X : InWindow x a b) (Y : InWindow y a b) :
    (0≤c.v → le (jacobian s c a) (secant s c x y) ∧ le (secant s c x y) (jacobian s c b)) ∧
    (c.v≤0 → le (jacobian s c b) (secant s c x y) ∧ le (secant s c x y) (jacobian s c a)) :=
  ⟨fun C => ⟨monotoneSec C X.1 Y.1,monotoneSec C X.2 Y.2⟩,
    fun C => ⟨antitoneSec C X.2 Y.2,antitoneSec C X.1 Y.1⟩⟩

theorem positiveSecant {s c a b x y : Value} (X : InWindow x a b) (Y : InWindow y a b)
    (H : (0≤c.v ∧ 0<(jacobian s c a).v) ∨ (c.v≤0 ∧ 0<(jacobian s c b).v)) :
    0<(secant s c x y).v := by
  have P {u v : Value} (L : le u v) (U : 0<u.v) : 0<v.v := by
    have T := Int.lt_of_lt_of_le (Int.mul_pos U v.pos) L
    exact Int.lt_of_not_ge (fun N => Int.not_le_of_gt T
      (Int.mul_nonpos_of_nonpos_of_nonneg N (Int.le_of_lt u.pos)))
  rcases H with ⟨C,J⟩|⟨C,J⟩
  · exact P ((secantBand X Y).1 C).1 J
  · exact P ((secantBand X Y).2 C).1 J

theorem negativeSecant {s c a b x y : Value} (X : InWindow x a b) (Y : InWindow y a b)
    (H : (0≤c.v ∧ (jacobian s c b).v<0) ∨ (c.v≤0 ∧ (jacobian s c a).v<0)) :
    (secant s c x y).v<0 := by
  have P {u v : Value} (L : le u v) (V : v.v<0) : u.v<0 := by
    have T := Int.lt_of_le_of_lt L (Int.mul_neg_of_neg_of_pos V u.pos)
    exact Int.lt_of_not_ge (fun N => Int.not_le_of_gt T
      (Int.mul_nonneg N (Int.le_of_lt v.pos)))
  rcases H with ⟨C,J⟩|⟨C,J⟩
  · exact P ((secantBand X Y).1 C).2 J
  · exact P ((secantBand X Y).2 C).2 J

theorem strict (r s c : Value) {a b : Value}
    (H : (0≤c.v ∧ 0<(jacobian s c a).v) ∨ (c.v≤0 ∧ 0<(jacobian s c b).v)) :
    NonlinearTaggedPush0305.StrictOn (change r s c) a b :=
  fun _ _ X Y L => QuadraticChange0305.strictly r s c L (positiveSecant X Y H)

theorem reverse (r s c : Value) {a b : Value}
    (H : (0≤c.v ∧ (jacobian s c b).v<0) ∨ (c.v≤0 ∧ (jacobian s c a).v<0)) :
    ∀ x y, InWindow x a b → InWindow y a b → lt x y → lt (change r s c y) (change r s c x) :=
  fun _ _ X Y L => QuadraticChange0305.strictlyReverse r s c L (negativeSecant Y X H)

theorem monotone (r s c : Value) {a b : Value}
    (H : (0≤c.v ∧ 0<(jacobian s c a).v) ∨ (c.v≤0 ∧ 0<(jacobian s c b).v)) :
    MonotoneMeshImage0305.Monotone (change r s c) a b := by
  intro x y X Y L
  by_cases D : lt x y
  · exact Int.le_of_lt (strict r s c H x y X Y D)
  · exact GaugeReplay.carryLe rfl (same r s c (Int.le_antisymm L (Int.le_of_not_gt D))) (Int.le_refl _)

#print axioms same
#print axioms secantBand
#print axioms strict
#print axioms reverse
#print axioms monotone
end CoefficientPole.QuadraticChangeWindow0305
