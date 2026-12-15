import BernsteinRecursive2010
import StructuralOrdinary2000
set_option autoImplicit false

namespace CoefficientPole.BernsteinRawQuadratic
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open RationalProgram (Away)
open BernsteinMidpoint2005 (Controls splitCheck)

def controls (c l q : Int) : Controls := (2*c,2*c+l,2*(c+l+q))

def row (c l q D : Int) (H : 0<D) : Row :=
  ⟨[c,l,q],D,Int.ne_of_gt H⟩

def check (c l q m : Int) : Bool := splitCheck (4*m) (controls c l q)

theorem exactCoordinates (c l q d v : Int) :
    BernsteinMidpoint2005.p (controls c l q) (d-v) v =
      2*(c*d*d+l*v*d+q*v*v) := by
  simp only [BernsteinMidpoint2005.p,controls,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_assoc, Int.mul_left_comm v d]
  simp only [Int.mul_comm v d]
  omega

private theorem horner (x : Value) (c l q : Int) :
    (E x [c,l,q]).v = x.d*(c*x.d*x.d+l*x.v*x.d+q*x.v*x.v) ∧
    (E x [c,l,q]).d = x.d*x.d*x.d := by
  simp only [E,List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,
    EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add]
  constructor <;> (try simp only [Int.mul_add,Int.add_mul]) <;> ac_rfl

theorem marginFromBound {c l q D m k : Int} (HD : 0<D) (HM : 0<m) (K : 2*D≤k*m)
    (H : BernsteinRecursive2010.Margin m (controls c l q)) (x : Value)
    (X : PoleFixture.In (atom 0) (atom 1) x) :
    Away k (read (row c l q D HD) x) := by
  have X0 : 0≤x.v := by
    simpa [WindowSlope.le,atom] using X.1
  have X1 : x.v≤x.d := by
    simpa [WindowSlope.le,atom] using X.2
  have W := H (x.d-x.v) x.v (by omega) X0
  rw [exactCoordinates,show x.d-x.v+x.v=x.d by omega] at W
  let A := x.d*x.d
  let Q := c*x.d*x.d+l*x.v*x.d+q*x.v*x.v
  have PA : 0<A := Int.mul_pos x.pos x.pos
  have M : m*A ≤ 2*Q := by simpa only [A,Q,Int.mul_assoc] using W
  have K0 : 0≤k := by
    by_cases P : 0≤k
    · exact P
    · have N := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : k≤0) (Int.le_of_lt HM)
      omega
  have U := Int.mul_le_mul_of_nonneg_right K (Int.le_of_lt PA)
  have V := Int.mul_le_mul_of_nonneg_left M K0
  have L : 2*(D*A)≤2*(k*Q) := by
    have chain : (2*D)*A≤k*(2*Q) :=
      Int.le_trans U (by simpa only [Int.mul_assoc] using V)
    simpa only [Int.mul_assoc,Int.mul_left_comm k] using chain
  have F : D*A≤k*Q := Int.le_of_mul_le_mul_right
    (by simpa only [Int.mul_comm 2] using L) (by decide)
  obtain ⟨EN,ED⟩ := horner x c l q
  left
  change (D*D)*(E x [c,l,q]).d ≤ k*(D*(E x [c,l,q]).v)
  rw [EN,ED]
  have T := Int.mul_le_mul_of_nonneg_right F (Int.mul_nonneg (Int.le_of_lt HD) (Int.le_of_lt x.pos))
  simpa only [A,Q,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using T

theorem margin {c l q D m k : Int} (HD : 0<D) (HM : 0<m) (K : 2*D≤k*m)
    (H : check c l q m=true) (x : Value)
    (X : PoleFixture.In (atom 0) (atom 1) x) : Away k (read (row c l q D HD) x) :=
  marginFromBound HD HM K (fun _ _ U V => BernsteinMidpoint2005.whole _ U V H) x X

theorem ordinary {c l q D m k : Int} (HD : 0<D) (HM : 0<m) (K0 : 0<k) (K : 2*D≤k*m)
    (H : check c l q m=true) (cs : List Value) :
    GaugeOrdinary.Conclusion
      (QuotientPacket.primitive cs (MasonGuardPacket.coefficients (row c l q D HD)))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients (row c l q D HD))) (atom 0) (atom 1) := by
  apply QuotientPacket.ordinary cs _ (by decide) K0
  intro x hx
  exact SquarefreeGuardTransfer.same_away K0 (MasonGuardPacket.readPacket _ x).symm
    (margin HD HM K H x hx)

theorem ordinaryRecursive {c l q D m k : Int} (depth : Nat)
    (HD : 0<D) (HM : 0<m) (K0 : 0<k) (K : 2*D≤k*m)
    (H : BernsteinRecursive2010.run m (controls c l q) depth=true) (cs : List Value) :
    GaugeOrdinary.Conclusion
      (QuotientPacket.primitive cs (MasonGuardPacket.coefficients (row c l q D HD)))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients (row c l q D HD))) (atom 0) (atom 1) := by
  apply QuotientPacket.ordinary cs _ (by decide) K0
  intro x hx
  exact SquarefreeGuardTransfer.same_away K0 (MasonGuardPacket.readPacket _ x).symm
    (marginFromBound HD HM K (BernsteinRecursive2010.sound depth H) x hx)

theorem offCenter (cs : List Value) :
    let p := row 65537 (-524288) 1048576 1048576 (by decide)
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients p))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients p)) (atom 0) (atom 1) :=
  ordinaryRecursive (D:=1048576) (m:=2) (k:=1048576) 2
    (by decide) (by decide) (by decide) (by decide) (by decide) cs

#eval BernsteinRecursive2010.run 2 (controls 65537 (-524288) 1048576) 1
#eval BernsteinRecursive2010.run 2 (controls 65537 (-524288) 1048576) 2
#eval check 262145 (-1048576) 1048576 2
theorem near (cs : List Value) :
    let p := row 262145 (-1048576) 1048576 1048576 (by decide)
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients p))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients p)) (atom 0) (atom 1) :=
  ordinary (D:=1048576) (m:=2) (k:=1048576) (by decide) (by decide) (by decide) (by decide) (by decide) cs

#print axioms exactCoordinates
#print axioms margin
#print axioms ordinary
#print axioms near
#print axioms ordinaryRecursive
#print axioms offCenter
end CoefficientPole.BernsteinRawQuadratic
