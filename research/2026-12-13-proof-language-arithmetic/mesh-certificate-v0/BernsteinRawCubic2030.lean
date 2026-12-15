import BernsteinCubic2025
import BernsteinCeil2025
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace CoefficientPole.BernsteinRawCubic
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open RationalProgram (Away)
open BernsteinCubic2025 (Controls p run sound double triple)

def poly (c l q r d v : Int) : Int := c*d*d*d+l*v*d*d+q*v*v*d+r*v*v*v

def controls (c l q r : Int) : Controls :=
  (triple c,triple c+l,triple c+double l+q,triple (c+l+q+r))

theorem exactCoordinates (c l q r d v : Int) :
    p (controls c l q r) (d-v) v = triple (poly c l q r d v) := by
  simp only [p,controls,poly,double,triple,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def row (c l q r D : Int) (H : 0<D) : Row :=
  ⟨[c,l,q,r],D,Int.ne_of_gt H⟩

theorem horner (x : Value) (c l q r : Int) :
    (E x [c,l,q,r]).v = x.d*poly c l q r x.d x.v ∧
    (E x [c,l,q,r]).d = x.d*x.d*x.d*x.d := by
  simp only [E,List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,
    EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add]
  constructor <;> (try simp only [poly,Int.mul_add,Int.add_mul]) <;> ac_rfl

theorem fromBound {c l q r D m k S : Int}
    (HD : 0<D) (SP : 0<S) (K0 : 0≤k) (K : S*D≤k*m)
    (x : Value) (W : m*x.d*x.d*x.d≤S*poly c l q r x.d x.v) :
    Away k (read (row c l q r D HD) x) := by
  let A := x.d*x.d*x.d
  let F := poly c l q r x.d x.v
  have PA : 0<A := Int.mul_pos (Int.mul_pos x.pos x.pos) x.pos
  have M : m*A≤S*F := by simpa only [A,F,Int.mul_assoc] using W
  have U := Int.mul_le_mul_of_nonneg_right K (Int.le_of_lt PA)
  have V := Int.mul_le_mul_of_nonneg_left M K0
  have T : (S*D)*A≤k*(S*F) := Int.le_trans U (by simpa only [Int.mul_assoc] using V)
  have G : (D*A)*S≤(k*F)*S := by
    have L : (D*A)*S=(S*D)*A := by ac_rfl
    have R : (k*F)*S=k*(S*F) := by ac_rfl
    rwa [L,R]
  have Z := Int.le_of_mul_le_mul_right G SP
  obtain ⟨EN,ED⟩ := horner x c l q r
  left
  change (D*D)*(E x [c,l,q,r]).d ≤ k*(D*(E x [c,l,q,r]).v)
  rw [EN,ED]
  have L := Int.mul_le_mul_of_nonneg_right Z (Int.mul_nonneg (Int.le_of_lt HD) (Int.le_of_lt x.pos))
  simpa only [A,F,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using L

theorem margin {c l q r D m k : Int} (depth : Nat)
    (HD : 0<D) (K0 : 0≤k) (K : 3*D≤k*m)
    (H : run m (controls c l q r) depth=true) (x : Value)
    (I : PoleFixture.In (atom 0) (atom 1) x) : Away k (read (row c l q r D HD) x) := by
  have X0 : 0≤x.v := by simpa [WindowSlope.le,atom] using I.1
  have X1 : x.v≤x.d := by simpa [WindowSlope.le,atom] using I.2
  have W := sound depth H (x.d-x.v) x.v (by omega) X0
  rw [exactCoordinates,show x.d-x.v+x.v=x.d by omega] at W
  have J (z : Int) : triple z = 3*z := by
    change z+z+z=(1+1+1)*z
    simp only [Int.add_mul,Int.one_mul]
  rw [J] at W
  exact fromBound HD (by decide) K0 K x W

theorem ordinary {c l q r D m k : Int} (depth : Nat)
    (HD : 0<D) (K0 : 0<k) (K : 3*D≤k*m)
    (H : run m (controls c l q r) depth=true) (cs : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients (row c l q r D HD)))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients (row c l q r D HD))) (atom 0) (atom 1) := by
  apply QuotientPacket.ordinary cs _ (by decide) K0
  intro x I
  exact SquarefreeGuardTransfer.same_away K0 (MasonGuardPacket.readPacket _ x).symm
    (margin depth HD (Int.le_of_lt K0) K H x I)

def fixture := controls 65537 (-458751) 524288 1048576
#eval (run 3 fixture 1,run 3 fixture 2)
theorem fixtureFTC (cs : List Value) :
    let p := row 65537 (-458751) 524288 1048576 1048576 (by decide)
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients p))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients p)) (atom 0) (atom 1) :=
  ordinary (D:=1048576) (m:=3) (k:=1048576) 2 (by decide) (by decide) (by decide) (by decide) cs

#print axioms exactCoordinates
#print axioms horner
#print axioms margin
#print axioms ordinary
#print axioms fixtureFTC
end CoefficientPole.BernsteinRawCubic
