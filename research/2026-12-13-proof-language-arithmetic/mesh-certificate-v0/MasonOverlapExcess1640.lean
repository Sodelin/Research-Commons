import MasonCanonicalMeetJoinDivides1635
set_option autoImplicit false
namespace CoefficientPole.MasonOverlapExcess
open MasonOuterWeights MasonOverlapMeetJoin
open MasonOverlapSideViews (L R)
open MasonWeightedDivisibility (powered against_weighted)
open MasonNestedPairwise (Pairwise)
open StockPolynomialPacking (Bezout)
open PolynomialPowerWronskian (power)
open RationalLinearBezout (power_left swap product_left)
open MasonTagCoalesce (rightJoin)
open IntegerRowArithmetic (plus_eval product_eval eval_identifies)
open IntegerSynthetic (eval)

abbrev leftEx (a b : Nat) : Nat := a-min a b
abbrev rightEx (a b : Nat) : Nat := b-min a b

private def unitLeft (p : List Int) : Bezout [1] p :=
  ⟨1,by decide,[1],[],by
    apply eval_identifies
    intro x
    rw [IntegerRowArithmetic.plus_eval,product_eval,product_eval]
    change (1+x*0)*(1+x*0)+eval x p*0=1+x*0
    rw [Int.mul_zero,Int.add_zero,Int.mul_zero,Int.add_zero,Int.one_mul]⟩

private def headBezout (p : List Int) (a b : Nat) :
    Bezout (power p (leftEx a b)) (power p (rightEx a b)) := by
  by_cases h : a ≤ b
  · have e : leftEx a b=0 := (congrArg (a-·) (Nat.min_eq_left h)).trans (Nat.sub_self a)
    rw [e]
    exact unitLeft _
  · have h := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have e : rightEx a b=0 := (congrArg (b-·) (Nat.min_eq_right h)).trans (Nat.sub_self b)
    rw [e]
    exact swap (unitLeft _)

def excessCoprime {rs : List (List Int)} (P : Exponents rs) (C : Pairwise rs) :
    Bezout (powered (relabel leftEx P)) (powered (relabel rightEx P)) :=
  match P,C with
  | .nil,.nil => unitLeft [1]
  | .cons (p:=p) a b T,.cons X S =>
    let a' := leftEx a b
    let b' := rightEx a b
    let V := headBezout p a b
    let W := power_left (against_weighted X (relabel rightEx T)) a'
    let X' := swap (power_left (against_weighted X (relabel leftEx T)) b')
    let Y := excessCoprime T S
    product_left (rightJoin V W) (rightJoin X' Y)

theorem leftFactor {rs : List (List Int)} (P : Exponents rs) (x : Int) :
    view (relabel L P) x = view (meet P) x * view (relabel leftEx P) x := by
  apply Eq.symm
  exact (plus_eval Nat.min leftEx P x).trans
    (congrArg (fun W=>view W x) (relabel_eq (fun a b=>Nat.add_sub_of_le (Nat.min_le_left a b)) P))

theorem rightFactor {rs : List (List Int)} (P : Exponents rs) (x : Int) :
    view (relabel R P) x = view (meet P) x * view (relabel rightEx P) x := by
  apply Eq.symm
  exact (plus_eval Nat.min rightEx P x).trans
    (congrArg (fun W=>view W x) (relabel_eq (fun a b=>Nat.add_sub_of_le (Nat.min_le_right a b)) P))

private theorem max_is_sum (a b : Nat) : min a b + (leftEx a b + rightEx a b) = max a b := by
  cases Nat.le_total a b with
  | inl h => simp only [leftEx,rightEx,Nat.min_eq_left h,Nat.max_eq_right h,Nat.sub_self,Nat.zero_add,Nat.add_sub_of_le h]
  | inr h => simp only [leftEx,rightEx,Nat.min_eq_right h,Nat.max_eq_left h,Nat.sub_self,Nat.add_zero,Nat.add_sub_of_le h]

theorem joinFactor {rs : List (List Int)} (P : Exponents rs) (x : Int) :
    view (join P) x = view (meet P) x * (view (relabel leftEx P) x * view (relabel rightEx P) x) := by
  apply Eq.symm
  rw [MasonOverlapMeetJoin.plus_eval leftEx rightEx P x,MasonOverlapMeetJoin.plus_eval Nat.min (fun a b=>leftEx a b+rightEx a b) P x]
  exact congrArg (fun W=>view W x) (relabel_eq max_is_sum P)

#print axioms excessCoprime
#print axioms leftFactor
#print axioms rightFactor
#print axioms joinFactor
end CoefficientPole.MasonOverlapExcess
