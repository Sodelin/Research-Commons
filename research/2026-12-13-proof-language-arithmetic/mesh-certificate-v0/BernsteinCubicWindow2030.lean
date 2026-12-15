import BernsteinWindow2015
import BernsteinCubic2025
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace CoefficientPole.BernsteinCubicWindow2030
open ModulusZone (Value)
open BernsteinCubic2025 (Controls p double triple)
open BernsteinWindow (gap stock left right low high coordinate)

def cube (c l q r S A : Int) : Int :=
  c*S*S*S + l*A*S*S + q*A*A*S + r*A*A*A

def mixed (c l q r S A B : Int) : Int :=
  triple (c*S*S*S) + l*S*S*(double A+B) +
    q*S*(A*A+double (A*B)) + triple (r*A*A*B)

def controls (c l q r S A B : Int) : Controls :=
  (triple (cube c l q r S A), mixed c l q r S A B,
    mixed c l q r S B A, triple (cube c l q r S B))

theorem blend (c l q r S A B u v : Int) :
    p (controls c l q r S A B) u v =
      triple (cube c l q r (S*(u+v)) (A*u+B*v)) := by
  simp only [p,controls,mixed,cube,triple,double,Int.add_mul,Int.mul_add]
  ac_rfl

theorem point_bound {a b x : Value} {c l q r m : Int}
    (n : Nat) (ab : 0<gap a b) (I : PoleFixture.In a b x)
    (H : BernsteinCubic2025.run m (controls c l q r (stock a b) (low a b) (high a b)) n=true) :
    m*x.d*x.d*x.d ≤ (3*stock a b*stock a b*stock a b)*cube c l q r x.d x.v := by
  have L : 0≤left a b x := Int.mul_nonneg (Int.le_of_lt a.pos) (by
    have J := I.2
    change x.v*b.d ≤ b.v*x.d at J
    omega)
  have R : 0≤right a b x := Int.mul_nonneg (Int.le_of_lt b.pos) (by
    have J := I.1
    change a.v*x.d ≤ x.v*a.d at J
    omega)
  have T := BernsteinCubic2025.sound n H (left a b x) (right a b x) L R
  rw [blend,(coordinate a b x).1,(coordinate a b x).2] at T
  let g := gap a b
  let s := stock a b
  have P : 0<g*g*g := Int.mul_pos (Int.mul_pos ab ab) ab
  have A : m*(g*x.d)*(g*x.d)*(g*x.d)=(m*x.d*x.d*x.d)*(g*g*g) := by ac_rfl
  have F (z : Int) : triple z=3*z := by unfold triple; omega
  have B : triple (cube c l q r (s*(g*x.d)) (s*g*x.v)) =
      ((3*s*s*s)*cube c l q r x.d x.v)*(g*g*g) := by
    rw [F]
    simp only [cube,Int.mul_add,Int.add_mul]
    ac_rfl
  change m*(g*x.d)*(g*x.d)*(g*x.d) ≤ triple (cube c l q r (s*(g*x.d)) (s*g*x.v)) at T
  rw [A,B] at T
  exact Int.le_of_mul_le_mul_right T P

example : controls 196611 (-1376253) 1572864 3145728 1 0 1 =
    (589833,-786420,-589809,10616850) := by decide

#print axioms blend
#print axioms point_bound
end CoefficientPole.BernsteinCubicWindow2030
