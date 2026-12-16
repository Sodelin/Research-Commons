import CompoundingSlotError0410
import PascalHorner0405
import CompoundingEuler0400
set_option autoImplicit false
namespace CoefficientPole.CompoundingSums0410
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (le)
open FactorialSeries0405 (term partialSum)
open CompoundingSlotError0410 (binTerm delta cap)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd carryLe)
local notation "M" => RealLinear.mul

theorem addZero (x : Value) : Same (add x (atom 0)) x := by
  simp [Same,add,AdjacentSplice.plus,atom,Int.mul_comm]

theorem swap (x y : Value) : Same (add x y) (add y x) := by
  simp only [Same,add,AdjacentSplice.plus,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_comm]

theorem regroup (x y z : Value) : Same (add x (add y z)) (add (add x y) z) := by
  simp only [Same,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem plusLe {x y z w : Value} (A : le x y) (B : le z w) : le (add x z) (add y w) := by
  have L := carryLe (swap z x) (swap z y) (Spike.Stack.monotone z A)
  exact Spike.Stack.transV L (Spike.Stack.monotone y B)

theorem dist (h a b : Value) : Same (M h (add a b)) (add (M h a) (M h b)) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem diffAdd (a b c d : Value) :
    Same (add (add a b) (neg (add c d))) (add (add a (neg c)) (add b (neg d))) := by
  simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.neg_add,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def sum (F : Nat → Value) (i : Nat) : Nat → Value
  | 0 => atom 0
  | m+1 => add (F i) (sum F (i+1) m)

theorem snoc (F : Nat → Value) (i m : Nat) :
    Same (sum F i (m+1)) (add (sum F i m) (F (i+m))) := by
  induction m generalizing i with
  | zero =>
    exact same_trans (addZero _) (same_trans (addZero _).symm (swap ..))
  | succ m I =>
    change Same (add (F i) (sum F (i+1) (m+1)))
      (add (add (F i) (sum F (i+1) m)) (F (i+(m+1))))
    rw [show i+(m+1)=i+1+m by omega]
    exact same_trans (carryAdd rfl (I _)) (regroup ..)

theorem sumLe {F G : Nat → Value} (H : ∀ i, le (F i) (G i)) (i m : Nat) :
    le (sum F i m) (sum G i m) := by
  induction m generalizing i with
  | zero => exact SignedOrderCore.refl _
  | succ m I => exact plusLe (H i) (I _)

theorem allFactorials (m : Nat) : Same (sum term 0 (m+1)) (partialSum m) := by
  induction m with
  | zero => exact addZero _
  | succ m I =>
    have H := snoc term 0 (m+1)
    rw [Nat.zero_add] at H
    exact same_trans H (same_trans (carryAdd I rfl) (FactorialSeries0405.step m).symm)

theorem sumScale (c : Value) (F : Nat → Value) (i m : Nat) :
    Same (sum (fun k => M c (F k)) i m) (M c (sum F i m)) := by
  induction m generalizing i with
  | zero => simp [sum,Same,atom,RealLinear.mul]
  | succ m I => exact same_trans (carryAdd rfl (I _)) (dist ..).symm

theorem sumDiff (F G : Nat → Value) (i m : Nat) :
    Same (add (sum F i m) (neg (sum G i m))) (sum (fun k => add (F k) (neg (G k))) i m) := by
  induction m generalizing i with
  | zero => rfl
  | succ m I => exact same_trans (diffAdd ..) (carryAdd rfl (I _))

theorem sumShift (F : Nat → Value) (i m : Nat) :
    sum F i m = sum (fun k => F (i+k)) 0 m := by
  have H (j : Nat) : sum F (i+j) m = sum (fun k => F (i+k)) j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m I =>
      change add (F (i+j)) (sum F (i+j+1) m)=
        add (F (i+j)) (sum (fun k => F (i+k)) (j+1) m)
      rw [Nat.add_assoc,I]
  exact H 0

theorem sumCongr {F G : Nat → Value} {i m : Nat} (H : ∀ k, k<m → Same (F (i+k)) (G (i+k))) :
    Same (sum F i m) (sum G i m) := by
  induction m generalizing i with
  | zero => rfl
  | succ m I =>
    apply carryAdd
    · exact H 0 (Nat.zero_lt_succ _)
    · apply I
      intro k K
      rw [show i+1+k=i+(k+1) by omega]
      exact H _ (Nat.succ_lt_succ K)
#print axioms allFactorials
#print axioms sumDiff
end CoefficientPole.CompoundingSums0410

