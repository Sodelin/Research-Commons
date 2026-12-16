import CompoundingSums0410
set_option autoImplicit false
namespace CoefficientPole.CompoundingAggregate0410
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (le)
open FactorialSeries0405 (fact factPos term partialSum)
open CompoundingSlotError0410 (binTerm delta cap)
open CompoundingSums0410 (sum addZero swap regroup sumLe sumShift sumScale sumCongr sumDiff allFactorials)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd carryLe)
local notation "M" => RealLinear.mul

def upper (n : Nat) (N : 0<n) : Value := ⟨3,Int.ofNat n,Int.ofNat_lt.mpr N⟩
def unit (n : Nat) (N : 0<n) : Value := ⟨1,Int.ofNat n,Int.ofNat_lt.mpr N⟩

theorem prefixBound (m : Nat) : le (partialSum m) (atom 3) := by
  cases m with
  | zero => decide
  | succ m =>
    have H := (FactorialSeries0405.finiteTail 1 (m+1) (Nat.succ_le_succ (Nat.zero_le _))).2
    change 1*(FactorialSeries0405.num (m+1)*1-2*fact (m+1))≤fact (m+1)-1 at H
    change FactorialSeries0405.num (m+1)*1≤3*fact (m+1)
    rw [Int.one_mul,Int.mul_one] at H
    rw [Int.mul_one]
    omega

private theorem zeroSum (i m : Nat) : Same (sum (fun _ => atom 0) i m) (atom 0) := by
  induction m generalizing i with
  | zero => rfl
  | succ m I =>
    exact same_trans (carryAdd (show Same (atom 0) (atom 0) from rfl) (I _)) (addZero _)

theorem whole {n : Nat} (N : 0<n) (m : Nat) :
    let D := add (partialSum (m+2)) (neg (sum (binTerm n N) 0 (m+3)))
    le (atom 0) D ∧ le D (upper n N) := by
  dsimp only
  let D := add (partialSum (m+2)) (neg (sum (binTerm n N) 0 (m+3)))
  have H : Same D (sum (delta n N) 0 (m+3)) :=
    same_trans (carryAdd (allFactorials (m+2)).symm rfl) (sumDiff term (binTerm n N) 0 (m+3))
  have P := sumLe (fun i => CompoundingSlotError0410.nonneg n N i) 0 (m+3)
  refine ⟨carryLe (zeroSum _ _) H.symm P,?_⟩
  have Z := CompoundingSlotError0410.twoSlots n N
  have Q : Same (sum (delta n N) 0 (m+3)) (sum (delta n N) 2 (m+1)) := by
    change Same (add (delta n N 0) (add (delta n N 1) (sum (delta n N) 2 (m+1)))) _
    have E (x : Value) : Same (add (atom 0) x) x := same_trans (swap ..) (addZero _)
    exact same_trans (carryAdd Z.1 (carryAdd Z.2 rfl)) (same_trans (E _) (E _))
  have R := sumLe (fun i => CompoundingSlotError0410.bounded n N i) 0 (m+1)
  have L : Same (sum (delta n N) 2 (m+1)) (sum (fun i => delta n N (i+2)) 0 (m+1)) := by
    rw [sumShift (delta n N) 2]
    apply sumCongr
    intro k K
    rw [Nat.add_comm 2]
    rfl
  have U : Same (sum (cap n N) 0 (m+1)) (M (unit n N) (partialSum m)) := by
    have E : Same (sum (cap n N) 0 (m+1)) (sum (fun i => M (unit n N) (term i)) 0 (m+1)) := by
      apply sumCongr
      intro i I
      simp [Same,cap,unit,term,RealLinear.mul]
    exact same_trans E (same_trans (sumScale ..) (prod rfl (allFactorials m)))
  apply Spike.Stack.transV (carryLe (same_trans (same_trans H Q) L).symm U R)
  change (1*FactorialSeries0405.num m)*Int.ofNat n≤3*(Int.ofNat n*fact m)
  simp only [Int.one_mul]
  have V := Int.mul_le_mul_of_nonneg_right (prefixBound m) (SignedOrderCore.weak (Int.ofNat_lt.mpr N))
  simpa only [le,partialSum,atom,Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using V

#print axioms whole
end CoefficientPole.CompoundingAggregate0410

