import BernsteinRecursiveGeneric2040
import RawMarginFTC2040
import BernsteinCeil2025
set_option autoImplicit false
namespace CoefficientPole.AdaptiveBernsteinAlias
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open AdjacentSplice (Same)
open BernsteinGeneric2035 (eval)
open BernsteinRecursiveGeneric2040 (run sound)

def represent (n : Nat) (c : Nat → Int) (D : Int) (P : 0<D) (x : Value) : Value :=
  ⟨eval c (x.d-x.v) x.v n, D*x.d^n, Int.mul_pos P (Int.pow_pos x.pos)⟩

theorem ordinary {p : Row} {n fuel : Nat} {lo hi D k : Int} {c : Nat → Int}
    (P : 0<D) (K : 0<k) (R : Bool)
    (L : D≤k*(if R then -hi else lo))
    (H : run n lo hi c fuel=true)
    (E : ∀ x, Same (represent n c D P x) (read p x)) (cs : List Value) :
    RawPointFTC.Ordinary p (atom 0) (atom 1) cs := by
  apply RawMarginFTC.ordinaryAliased cs (by decide) K R (represent n c D P) E
  intro x I
  have U : 0≤x.d-x.v := by
    have J : x.v≤x.d := by simpa [WindowSlope.le,atom] using I.2
    omega
  have V : 0≤x.v := by simpa [WindowSlope.le,atom] using I.1
  have B := sound n fuel H _ _ U V
  rw [show x.d-x.v+x.v=x.d by omega] at B
  have Z : 0≤x.d^n := Int.le_of_lt (Int.pow_pos x.pos)
  cases R with
  | false =>
    change D*x.d^n ≤ k*eval c (x.d-x.v) x.v n
    change D≤k*lo at L
    exact Int.le_trans (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right L Z)
      (Int.mul_le_mul_of_nonneg_left B.1 (Int.le_of_lt K))
  | true =>
    change D*x.d^n ≤ k*(-eval c (x.d-x.v) x.v n)
    change D≤k*(-hi) at L
    have N : (-hi)*x.d^n≤-eval c (x.d-x.v) x.v n := by
      rw [Int.neg_mul]
      omega
    exact Int.le_trans (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right L Z)
      (Int.mul_le_mul_of_nonneg_left N (Int.le_of_lt K))

def power (d v : Int) : Int :=
  393222*d*d*d*d-3145728*v*d*d*d+6291480*v*v*d*d-48*v*v*v*d+30*v*v*v*v

def fixture : Row := ⟨[393222,-3145728,6291480,-48,30],6291456,by decide⟩

def ctr (i : Nat) : Int := ([393222,-393210,-131062,1179654,3538956] : List Int)[i]?.getD 0

private theorem e0 : ctr 0 = 393222 := rfl
private theorem e1 : ctr 1 = -393210 := rfl
private theorem e2 : ctr 2 = -131062 := rfl
private theorem e3 : ctr 3 = 1179654 := rfl
private theorem e4 : ctr 4 = 3538956 := rfl

private theorem pull (a b c d k : Int) : a*(b*(c*(d*k)))=k*(a*(b*(c*d))) := by ac_rfl

theorem controlExact (d v : Int) :
    eval ctr (d-v) v 4 = power d v := by
  simp only [eval,Nat.reduceAdd,Nat.zero_add,Int.reduceAdd,Int.zero_add,e0,e1,e2,e3,e4,power,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [pull d d d d 393222,
    pull d d d v 393222,
    pull d d v v 393222,
    pull d v v v 393222,
    pull v v v v 393222,
    pull d d d d 393210,
    pull d d d v 393210,
    pull d d v v 393210,
    pull d v v v 393210,
    pull v v v v 393210,
    pull d d d d 131062,
    pull d d d v 131062,
    pull d d v v 131062,
    pull d v v v 131062,
    pull v v v v 131062,
    pull d d d d 1179654,
    pull d d d v 1179654,
    pull d d v v 1179654,
    pull d v v v 1179654,
    pull v v v v 1179654,
    pull d d d d 3538956,
    pull d d d v 3538956,
    pull d d v v 3538956,
    pull d v v v 3538956,
    pull v v v v 3538956,
    pull d d d d 3145728,
    pull d d d v 3145728,
    pull d d v v 3145728,
    pull d v v v 3145728,
    pull v v v v 3145728,
    pull d d d d 6291480,
    pull d d d v 6291480,
    pull d d v v 6291480,
    pull d v v v 48291480,
    pull v v v v 30291480,
    pull d d d d 6,
    pull d d d v 6,
    pull d d v v 6,
    pull d v v v 48,
    pull v v v v 30]
  omega

theorem hornerStock (x : Value) :
    (MasonGuardRational.E x fixture.num).v = x.d*power x.d x.v ∧
    (MasonGuardRational.E x fixture.num).d = x.d^4*x.d := by
  simp only [fixture,MasonGuardRational.E,List.map_cons,List.map_nil,
    FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add]
  constructor
  · simp only [power,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  · simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc]

theorem exactAlias (x : Value) : Same (represent 4 ctr 6291456 (by decide) x) (read fixture x) := by
  unfold Same represent MasonGuardRational.read RealLinear.mul
  change eval ctr (x.d-x.v) x.v 4 * (6291456*6291456*(MasonGuardRational.E x fixture.num).d) =
    (6291456*(MasonGuardRational.E x fixture.num).v)*(6291456*x.d^4)
  rw [(hornerStock x).1,(hornerStock x).2,controlExact]
  ac_rfl

#eval (run 4 6 3538956 ctr 1,run 4 6 3538956 ctr 2)
theorem quarticFTC (cs : List Value) : RawPointFTC.Ordinary fixture (atom 0) (atom 1) cs :=
  ordinary (fuel:=2) (lo:=6) (hi:=3538956) (k:=1048576)
    (by decide) (by decide) false (by decide) (by decide) exactAlias cs

#print axioms ordinary
#print axioms controlExact
#print axioms exactAlias
#print axioms quarticFTC
end CoefficientPole.AdaptiveBernsteinAlias
