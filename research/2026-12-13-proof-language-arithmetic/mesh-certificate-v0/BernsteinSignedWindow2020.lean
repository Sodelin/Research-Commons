import BernsteinWindow2015
import BernsteinSigned2015
set_option autoImplicit false
namespace CoefficientPole.BernsteinSignedWindow
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open BernsteinRawQuadratic (row)
open BernsteinWindow (controls stock low high gap)
open RationalProgram (Away)
open MovingWindow (atom)
open BernsteinSigned2015 (neg)

theorem controlsNeg (c l q D A B : Int) :
    controls (-c) (-l) (-q) D A B = neg (controls c l q D A B) := by
  unfold controls neg BernsteinWindow.quad
  simp only [Int.neg_mul,Int.mul_neg]
  congr 1 <;> first | omega | (congr 1 <;> omega)

private theorem readNegParts (c l q D : Int) (HD : 0<D) (x : Value) :
    (read (row (-c) (-l) (-q) D HD) x).v = -(read (row c l q D HD) x).v ∧
    (read (row (-c) (-l) (-q) D HD) x).d = (read (row c l q D HD) x).d := by
  simp only [MasonGuardRational.read,row,E,List.map_cons,List.map_nil,FiniteHornerModulus.eval,
    RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_one,Int.one_mul,
    Int.mul_zero,Int.zero_mul,Int.zero_add,Int.mul_neg,Int.neg_mul,Int.mul_add]
  constructor
  · omega
  · exact True.intro

theorem negativeMargin {a b : Value} {c l q D m k : Int} (depth : Nat)
    (ab : 0<gap a b) (HD : 0<D) (K0 : 0≤k) (M : 0<m)
    (K : (2*stock a b*stock a b)*D≤k*m)
    (H : BernsteinRecursive2010.run m (neg (controls c l q (stock a b) (low a b) (high a b))) depth=true)
    (x : Value) (I : PoleFixture.In a b x) :
    (read (row c l q D HD) x).d ≤ k*(-(read (row c l q D HD) x).v) := by
  have P := BernsteinWindow.pointBound (c:= -c) (l:= -l) (q:= -q) depth ab I
    (by rw [controlsNeg]; exact H)
  have A : 0 < x.d*x.d := Int.mul_pos x.pos x.pos
  have L : 0 < m*(x.d*x.d) := Int.mul_pos M A
  have S : 0 ≤ 2*stock a b*stock a b :=
    Int.le_of_lt (Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos a.pos b.pos)) (Int.mul_pos a.pos b.pos))
  have Q : 0 < BernsteinWindow.quad (-c) (-l) (-q) x.d x.v := by
    by_cases T : 0 < BernsteinWindow.quad (-c) (-l) (-q) x.d x.v
    · exact T
    · have U := Int.mul_nonpos_of_nonneg_of_nonpos S (by omega : BernsteinWindow.quad (-c) (-l) (-q) x.d x.v ≤ 0)
      rw [Int.mul_assoc m] at P
      omega
  have e : 0 < (read (row (-c) (-l) (-q) D HD) x).v := by
    have F : 0<D*x.d*BernsteinWindow.quad (-c) (-l) (-q) x.d x.v :=
      Int.mul_pos (Int.mul_pos HD x.pos) Q
    simpa only [MasonGuardRational.read,row,E,List.map_cons,List.map_nil,FiniteHornerModulus.eval,
      RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_one,Int.one_mul,
      Int.mul_zero,Int.zero_mul,Int.zero_add,Int.mul_add,Int.add_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.add_zero,BernsteinWindow.quad] using F
  have R := BernsteinWindow.margin (c:= -c) (l:= -l) (q:= -q) depth ab HD K0 K
    (by rw [controlsNeg]; exact H) x I
  obtain ⟨V,T⟩ := readNegParts c l q D HD x
  rcases R with A'|B'
  · rwa [V,T] at A'
  · have L' := Int.mul_nonpos_of_nonneg_of_nonpos K0 (by omega : -(read (row (-c) (-l) (-q) D HD) x).v ≤ 0)
    have P' := (read (row (-c) (-l) (-q) D HD) x).pos
    omega

theorem negativeOrdinary {a b : Value} {c l q D m k : Int} (depth : Nat)
    (ab : 0<gap a b) (HD : 0<D) (K0 : 0<k) (M : 0<m)
    (K : (2*stock a b*stock a b)*D≤k*m)
    (H : BernsteinRecursive2010.run m (neg (controls c l q (stock a b) (low a b) (high a b))) depth=true)
    (cs : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients (row c l q D HD)))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients (row c l q D HD))) a b := by
  have ab' : WindowSlope.le a b := by unfold gap at ab; unfold WindowSlope.le; omega
  apply QuotientPacket.ordinary cs _ ab' K0
  intro x I
  exact SquarefreeGuardTransfer.same_away K0 (MasonGuardPacket.readPacket _ x).symm
    (.inr (negativeMargin depth ab HD (Int.le_of_lt K0) M K H x I))

def fixture := controls (-262145) 1048576 (-1048576) 1 (-2) 3
#eval BernsteinSigned2015.sign 2 fixture 1

theorem negativeExample (cs : List Value) :
    let p := row (-262145) 1048576 (-1048576) 1048576 (by decide)
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients p))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients p)) (atom (-2)) (atom 3) :=
  negativeOrdinary (D:=1048576) (m:=2) (k:=1048576) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cs

#print axioms controlsNeg
#print axioms negativeMargin
#print axioms negativeOrdinary
#print axioms negativeExample
end CoefficientPole.BernsteinSignedWindow
