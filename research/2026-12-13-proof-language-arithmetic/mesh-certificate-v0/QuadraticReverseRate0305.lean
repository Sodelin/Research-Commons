import QuadraticChangeWindow0305
set_option autoImplicit false
namespace CoefficientPole.QuadraticReverseRate0305
open ModulusZone (Value)
open RelationalTail (Sep)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open QuadraticChange0305 (change secant jacobian)
open SignedOrderCore (mulPos)

theorem reverseRate (r s c : Value) {x y w : Value} {j : Int}
    (W : w.v<0) (B : le (secant s c y x) w) (H : Sep j x y) :
    Sep (j*w.d) (change r s c y) (change r s c x) := by
  let f := change r s c y
  let g := change r s c x
  let z := secant s c y x
  let U := x.d*y.d
  let V := f.d*g.d
  let A := y.v*x.d-x.v*y.d
  let D := g.v*f.d-f.v*g.d
  have Z : z.d≤w.d*(-z.v) := by
    have T := Int.mul_le_mul_of_nonneg_right (show w.v≤(-1:Int) by omega) (Int.le_of_lt z.pos)
    change z.v*w.d ≤ w.v*z.d at B
    rw [Int.neg_mul,Int.one_mul] at T
    have Q := Int.neg_le_neg (Int.le_trans B T)
    rw [Int.neg_neg,←Int.neg_mul,Int.mul_comm (-z.v)] at Q
    exact Q
  have H0 : U≤j*A := H
  have UF : 0<U := mulPos x.pos y.pos
  have L : U*z.d≤(j*A)*(w.d*(-z.v)) := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right H0 (Int.le_of_lt z.pos))
    (Int.mul_le_mul_of_nonneg_left Z (Int.le_trans (Int.le_of_lt UF) H0))
  have E := QuadraticChange0305.exact r s c y x
  change ((x.v*y.d-y.v*x.d)*z.v)*(g.d*f.d) =
     (g.v*f.d+(-f.v)*g.d)*((x.d*y.d)*z.d) at E
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm g.d f.d] at E
  have EA : x.v*y.d-y.v*x.d = -A := by dsimp [A]; omega
  rw [EA,Int.neg_mul,←Int.mul_neg] at E
  change (A*(-z.v))*V = D*(U*z.d) at E
  change V ≤ (j*w.d)*D
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos UF z.pos)
  calc
    V*(U*z.d) = (U*z.d)*V := Int.mul_comm _ _
    _ ≤ ((j*A)*(w.d*(-z.v)))*V := Int.mul_le_mul_of_nonneg_right L
      (Int.le_of_lt (mulPos f.pos g.pos))
    _ = (j*w.d)*((A*(-z.v))*V) := by ac_rfl
    _ = ((j*w.d)*D)*(U*z.d) := by rw [E]; ac_rfl

theorem endpoint (r s c : Value) {a b : Value}
    (H : (0≤c.v ∧ (jacobian s c b).v<0) ∨ (c.v≤0 ∧ (jacobian s c a).v<0)) :
    ∃ n : Int, 0<n ∧ ∀ j x y, InWindow x a b → InWindow y a b →
      Sep j x y → Sep (j*n) (change r s c y) (change r s c x) := by
  rcases H with ⟨C,B⟩|⟨C,B⟩
  · exact ⟨_,(jacobian s c b).pos,fun _ _ _ X Y L =>
      reverseRate r s c B ((QuadraticChangeWindow0305.secantBand Y X).1 C).2 L⟩
  · exact ⟨_,(jacobian s c a).pos,fun _ _ _ X Y L =>
      reverseRate r s c B ((QuadraticChangeWindow0305.secantBand Y X).2 C).2 L⟩

#print axioms reverseRate
#print axioms endpoint
end CoefficientPole.QuadraticReverseRate0305
