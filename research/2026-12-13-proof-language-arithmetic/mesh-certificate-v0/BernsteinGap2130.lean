import BernsteinLeafScale2120
set_option autoImplicit false
namespace CoefficientPole.BernsteinGap2130
open BernsteinEnvelope2105 (Bound lb rb cap initial child descend)
open BernsteinSplitGeneric2040 (left right reverse shift linear scaled)
open BernsteinGeneric2035 (eval)
def diff (c : Nat → Int) (i : Nat) := c (i+1)-c i

theorem left_diff (d : Nat) (c : Nat → Int) (i : Nat) (I : i≤d) :
    diff (left (d+1) c) i = left d (diff c) i := by
  have Z : eval (diff c) 1 1 i = eval (shift c) 1 1 i - eval c 1 1 i := by
    simpa only [diff,shift,Int.sub_eq_add_neg,Int.one_mul,Int.neg_mul] using linear 1 (-1) 1 1 (shift c) c i
  change (2:Int)^(d+1-(i+1))*(1*eval c 1 1 i+1*eval (shift c) 1 1 i) -
    2^(d+1-i)*eval c 1 1 i = 2^(d-i)*eval (diff c) 1 1 i
  rw [Z,show d+1-(i+1)=d-i by omega,show d+1-i=d-i+1 by omega,Int.pow_succ,
    Int.one_mul,Int.one_mul,Int.mul_assoc,←Int.mul_sub]
  congr 1
  omega

theorem right_diff (d : Nat) (c : Nat → Int) (i : Nat) (I : i≤d) :
    diff (right (d+1) c) i = right d (diff c) i := by
  have T : eval (diff (reverse (d+1) c)) 1 1 (d-i) =
      (-1)*eval (reverse d (diff c)) 1 1 (d-i) := by
    rw [←scaled]
    apply BernsteinGeneric2035.congr
    intro j hj
    simp only [diff,reverse]
    rw [show d+1-(j+1)=d-j by omega,show d+1-j=d-j+1 by omega]
    omega
  have H := left_diff d (reverse (d+1) c) (d-i) (Nat.sub_le _ _)
  unfold diff at H
  change left (d+1) (reverse (d+1) c) (d+1-(i+1)) -
    left (d+1) (reverse (d+1) c) (d+1-i) = left d (reverse d (diff c)) (d-i)
  rw [show d+1-(i+1)=d-i by omega,show d+1-i=d-i+1 by omega]
  have A : left d (diff (reverse (d+1) c)) (d-i) = -left d (reverse d (diff c)) (d-i) := by
    unfold left
    rw [T,Int.neg_mul,Int.one_mul,Int.mul_neg]
  have B := H.trans A
  omega

variable {d : Nat} {c : Nat → Int} {M : Int}
theorem lbGap (h : Bound d (diff c) M) : Bound d (diff (left (d+1) c)) (2^d*M) := by
  intro i I
  rw [left_diff d c i I]
  exact lb h i I

theorem rbGap (h : Bound d (diff c) M) : Bound d (diff (right (d+1) c)) (2^d*M) := by
  intro i I
  rw [right_diff d c i I]
  exact rb h i I

theorem pathGap (path : List Bool) (h : Bound d (diff c) M) :
    Bound d (diff (descend (d+1) c path)) ((2^d)^path.length*M) := by
  induction path generalizing c M with
  | nil => rw [descend,List.length_nil,Int.pow_zero,Int.one_mul]; exact h
  | cons b bs ih =>
    rw [descend,List.length_cons,Int.pow_succ,Int.mul_assoc]
    apply ih
    cases b
    · exact rbGap h
    · exact lbGap h

theorem lowerPath (path : List Bool) (h : ∀ i, i≤d → -M ≤ diff c i) :
    ∀ i, i≤d → -((2^d)^path.length*M) ≤ diff (descend (d+1) c path) i := by
  induction path generalizing c M with
  | nil => rw [descend,List.length_nil,Int.pow_zero,Int.one_mul]; exact h
  | cons b bs ih =>
    rw [descend,List.length_cons,Int.pow_succ,Int.mul_assoc]
    apply ih
    intro i I
    rw [←Int.mul_neg]
    cases b with
    | false =>
      change _ ≤ diff (right (d+1) c) i
      rw [right_diff d c i I]
      exact BernsteinLeafScale2120.right_ge h i I
    | true =>
      change _ ≤ diff (left (d+1) c) i
      rw [left_diff d c i I]
      exact BernsteinLeafScale2120.left_ge h i I

#print axioms lowerPath
#print axioms left_diff
#print axioms right_diff
#print axioms pathGap
end CoefficientPole.BernsteinGap2130
