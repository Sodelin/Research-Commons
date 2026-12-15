import FiniteIntervalBounds
import FiniteModulusSum
import TubeAtlas
set_option autoImplicit false
namespace FiniteProductModulus
open ModulusZone (Value)
open MovingWindow (Near)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open FiniteIntervalBounds (Bounded)

private theorem commutes (x y : Value) : mul x y = mul y x := by
  have ext {u v : Value} (hn : u.v=v.v) (hd : u.d=v.d) : u=v := by
    cases u;cases v;dsimp only at hn hd;cases hn;cases hd;rfl
  exact ext (timesComm _ _) (timesComm _ _)

theorem bounded_product_near {j M N : Int} (hj : 0<j) {x y u v : Value}
    (yb : Bounded M y) (ub : Bounded N u)
    (xy : Near ((2*j)*N) x y) (uv : Near ((2*j)*M) u v) :
    Near j (mul x u) (mul y v) := by
  have t : 0<2*j := mulPos (positive 1) hj
  have l := RateContinuity.pull t (RealLinear.slope x y u) ub xy
  have r := RateContinuity.pull t (RealLinear.slope u v y) yb uv
  rw [commutes u y,commutes v y] at r
  exact TubeAtlas.near_join l r

theorem product (F G : Value → Value) (I : Value → Prop) {j a b M N : Int}
    (hj : 0<j) (ha : 0<a) (hb : 0<b)
    (f : ∀ x y, I x → I y → Near a x y → Near ((2*j)*N) (F x) (F y))
    (g : ∀ x y, I x → I y → Near b x y → Near ((2*j)*M) (G x) (G y))
    (fb : ∀ x, I x → Bounded M (F x)) (gb : ∀ x, I x → Bounded N (G x))
    {x y : Value} (ix : I x) (iy : I y) (e : Near (a+b) x y) :
      Near j (mul (F x) (G x)) (mul (F y) (G y)) := by
  have w := FiniteModulusSum.int_sum a b ha hb
  exact bounded_product_near hj (fb y iy) (gb x ix)
    (f x y ix iy (FiniteModulusSum.monotone ha w.1 e))
    (g x y ix iy (FiniteModulusSum.monotone hb w.2 e))

#print axioms bounded_product_near
#print axioms product
end FiniteProductModulus
