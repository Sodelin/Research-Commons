import BernsteinRawQuadratic2010
set_option autoImplicit false
namespace CoefficientPole.BernsteinWindow
open ModulusZone (Value)
open MovingWindow (atom)
open BernsteinMidpoint2005 (Controls p)
open RationalProgram (Away)
open MasonGuardRational (E read)
open BernsteinRawQuadratic (row)

def quad (c l q d n : Int) : Int := c*d*d+l*n*d+q*n*n

def controls (c l q D A B : Int) : Controls :=
  (2*quad c l q D A,2*c*D*D+l*(A+B)*D+2*q*A*B,2*quad c l q D B)

private theorem double (v : Int) : (2:Int)*v=v+v := by
  change (1+1)*v=v+v
  rw [Int.add_mul, Int.one_mul]

theorem blend (c l q D A B u v : Int) :
    p (controls c l q D A B) u v = 2*quad c l q (D*(u+v)) (A*u+B*v) := by
  simp only [p,controls,quad,double,Int.mul_add,Int.add_mul]
  ac_rfl

def gap (a b : Value) : Int := b.v*a.d-a.v*b.d
def stock (a b : Value) : Int := a.d*b.d
def left (a b x : Value) : Int := a.d*(b.v*x.d-x.v*b.d)
def right (a b x : Value) : Int := b.d*(x.v*a.d-a.v*x.d)
def low (a b : Value) : Int := a.v*b.d
def high (a b : Value) : Int := b.v*a.d

theorem coordinate (a b x : Value) :
    left a b x+right a b x=gap a b*x.d ∧
    low a b*left a b x+high a b*right a b x=stock a b*gap a b*x.v := by
  constructor
  · simp only [left,right,gap,Int.mul_sub,Int.sub_mul,Int.mul_assoc]
    rw [show a.d*(x.v*b.d)=b.d*(x.v*a.d) by ac_rfl,
      show a.d*(b.v*x.d)=b.v*(a.d*x.d) by ac_rfl,
      show b.d*(a.v*x.d)=a.v*(b.d*x.d) by ac_rfl]
    omega
  · simp only [left,right,low,high,stock,gap,Int.mul_sub,Int.sub_mul]
    have C : a.v*b.d*(a.d*(b.v*x.d))=b.v*a.d*(b.d*(a.v*x.d)) := by ac_rfl
    have A : a.v*b.d*(a.d*(x.v*b.d))=a.d*b.d*(a.v*b.d)*x.v := by ac_rfl
    have B : b.v*a.d*(b.d*(x.v*a.d))=a.d*b.d*(b.v*a.d)*x.v := by ac_rfl
    rw [C,A,B]
    omega

theorem pointBound {a b x : Value} {c l q m : Int}
    (depth : Nat) (ab : 0<gap a b) (I : PoleFixture.In a b x)
    (H : BernsteinRecursive2010.run m (controls c l q (stock a b) (low a b) (high a b))
        depth = true) :
    m*x.d*x.d ≤ (2*stock a b*stock a b)*quad c l q x.d x.v := by
  have L : 0≤left a b x := Int.mul_nonneg (Int.le_of_lt a.pos) (by have J := I.2; change x.v*b.d ≤ b.v*x.d at J; omega)
  have R : 0≤right a b x := Int.mul_nonneg (Int.le_of_lt b.pos) (by have J := I.1; change a.v*x.d ≤ x.v*a.d at J; omega)
  have T := BernsteinRecursive2010.sound depth H (left a b x) (right a b x) L R
  rw [blend,(coordinate a b x).1,(coordinate a b x).2] at T
  let g := gap a b
  let s := stock a b
  have P : 0<g*g := Int.mul_pos ab ab
  have A : m*(g*x.d)*(g*x.d)=(m*x.d*x.d)*(g*g) := by ac_rfl
  have B : 2*quad c l q (s*(g*x.d)) (s*g*x.v)=
      ((2*s*s)*quad c l q x.d x.v)*(g*g) := by
    simp only [quad,Int.mul_add,Int.add_mul]
    ac_rfl
  change m*(g*x.d)*(g*x.d) ≤ 2*quad c l q (s*(g*x.d)) (s*g*x.v) at T
  rw [A,B] at T
  exact Int.le_of_mul_le_mul_right T P

private theorem horner (x : Value) (c l q : Int) :
    (E x [c,l,q]).v = x.d*(c*x.d*x.d+l*x.v*x.d+q*x.v*x.v) ∧
    (E x [c,l,q]).d = x.d*x.d*x.d := by
  simp only [E,List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,
    EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add]
  constructor <;> (try simp only [Int.mul_add,Int.add_mul]) <;> ac_rfl

theorem margin {a b : Value} {c l q D m k : Int} (depth : Nat)
    (ab : 0<gap a b) (HD : 0<D) (K0 : 0≤k)
    (K : (2*stock a b*stock a b)*D≤k*m)
    (H : BernsteinRecursive2010.run m (controls c l q (stock a b) (low a b) (high a b)) depth=true)
    (x : Value) (I : PoleFixture.In a b x) :
    Away k (read (row c l q D HD) x) := by
  let S := 2*stock a b*stock a b
  let A := x.d*x.d
  let Q := quad c l q x.d x.v
  have SP : 0<S := Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos a.pos b.pos)) (Int.mul_pos a.pos b.pos)
  have AP : 0<A := Int.mul_pos x.pos x.pos
  have M : m*A≤S*Q := by
    simpa only [S,A,Q,Int.mul_assoc] using pointBound depth ab I H
  have U := Int.mul_le_mul_of_nonneg_right K (Int.le_of_lt AP)
  have V := Int.mul_le_mul_of_nonneg_left M K0
  have T : (S*D)*A≤k*(S*Q) :=
    Int.le_trans U (by simpa only [Int.mul_assoc] using V)
  have J : (D*A)*S≤(k*Q)*S := by
    have E1 : (D*A)*S=(S*D)*A := by ac_rfl
    have E2 : (k*Q)*S=k*(S*Q) := by ac_rfl
    rwa [E1,E2]
  have F := Int.le_of_mul_le_mul_right J SP
  obtain ⟨EN,ED⟩ := horner x c l q
  left
  change (D*D)*(E x [c,l,q]).d ≤ k*(D*(E x [c,l,q]).v)
  rw [EN,ED]
  have Z := Int.mul_le_mul_of_nonneg_right F (Int.mul_nonneg (Int.le_of_lt HD) (Int.le_of_lt x.pos))
  simpa only [A,Q,quad,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using Z

theorem ordinary {a b : Value} {c l q D m k : Int} (depth : Nat)
    (ab : 0<gap a b) (HD : 0<D) (K0 : 0<k)
    (K : (2*stock a b*stock a b)*D≤k*m)
    (H : BernsteinRecursive2010.run m (controls c l q (stock a b) (low a b) (high a b)) depth=true)
    (cs : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients (row c l q D HD)))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients (row c l q D HD))) a b := by
  have ab' : WindowSlope.le a b := by unfold gap at ab; unfold WindowSlope.le; omega
  apply QuotientPacket.ordinary cs _ ab' K0
  intro x I
  exact SquarefreeGuardTransfer.same_away K0 (MasonGuardPacket.readPacket _ x).symm
    (margin depth ab HD (Int.le_of_lt K0) K H x I)

open MovingWindow (atom)
def fixture : Controls := controls 262145 (-1048576) 1048576
  (stock (atom (-2)) (atom 3)) (low (atom (-2)) (atom 3)) (high (atom (-2)) (atom 3))

#eval (BernsteinRecursive2010.run 2 fixture 0, BernsteinRecursive2010.run 2 fixture 1)

theorem signedWindowFTC (cs : List Value) :
    let p := row 262145 (-1048576) 1048576 1048576 (by decide)
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients p))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients p)) (atom (-2)) (atom 3) :=
  ordinary (D:=1048576) (m:=2) (k:=1048576) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) cs

#print axioms blend
#print axioms coordinate
#print axioms pointBound
#print axioms margin
#print axioms ordinary
#print axioms signedWindowFTC
end CoefficientPole.BernsteinWindow
