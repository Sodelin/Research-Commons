import CompoundingAggregate0410
import CompoundingEuler0400
import PascalHorner0405
set_option autoImplicit false
namespace CoefficientPole.CompoundingBinomial0410
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom Near)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (le)
open FactorialSeries0405 (partialSum)
open CompoundingAggregate0410 (unit upper)
open CompoundingSlotError0410 (binTerm)
open CompoundingSums0410 (sum sumShift sumCongr dist)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd carryLe)
open PascalHorner0405 (row atSlot)
open FiniteHornerModulus (eval)
open ListDegree (coefficients)
open FinitePascal0405 (coeff)
open RationalShiftFactor0000 (power)
local notation "M" => RealLinear.mul

private theorem plusLength (p q : List Int) :
    (IntegerRowArithmetic.plus p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [IntegerRowArithmetic.plus]
  | cons a p I =>
    cases q with
    | nil => simp [IntegerRowArithmetic.plus]
    | cons b q =>
      change (IntegerRowArithmetic.plus p q).length+1=max (p.length+1) (q.length+1)
      rw [I,Nat.succ_max_succ]

theorem rowLength (n : Nat) : (row n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n I =>
    rw [row,plusLength,List.length_cons,Nat.max_eq_right (Nat.le_succ _),I]

private theorem assoc (x y z : Value) : Same (M x (M y z)) (M (M y x) z) := by
  simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem expand (h : Value) (p : List Int) (i : Nat) :
    Same (M (power h i) (eval h (p.map atom)))
      (sum (fun k => M (power h (i+k)) (atom (coefficients p k))) 0 p.length) := by
  induction p generalizing i with
  | nil => simp [eval,sum,Same,atom,RealLinear.mul]
  | cons c p I =>
    let F : Nat → Value := fun k => M (power h (i+k)) (atom (coefficients (c::p) k))
    change Same (M (power h i) (add (M h (eval h (p.map atom))) (atom c)))
      (add (F 0) (sum F 1 p.length))
    have T := I (i+1)
    have E : Same (sum (fun k => M (power h (i+1+k)) (atom (coefficients p k))) 0 p.length)
        (sum F 1 p.length) := by
      rw [sumShift F 1 p.length]
      apply sumCongr
      intro k K
      have G : i+1+(0+k)=i+(1+(0+k)) := by omega
      unfold F
      rw [G,show 1+(0+k)=(0+k)+1 by omega]
      rfl
    have R : Same (M (power h i) (M h (eval h (p.map atom)))) (sum F 1 p.length) :=
      same_trans (assoc ..) (same_trans T E)
    exact same_trans (dist ..) (same_trans (CompoundingSums0410.swap ..)
      (carryAdd (by simp only [F,Nat.add_zero]; rfl) R))

private theorem powerUnit (n : Nat) (N : 0<n) (k : Nat) :
    (power (unit n N) k).v=1 ∧ (power (unit n N) k).d=(Int.ofNat n)^k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k I =>
    obtain ⟨A,B⟩ := I
    change 1*(power (unit n N) k).v=1 ∧
      Int.ofNat n*(power (unit n N) k).d=(Int.ofNat n)^(k+1)
    rw [A,B,Int.pow_succ,Int.mul_comm (Int.ofNat n),Int.one_mul]
    exact ⟨rfl,rfl⟩

theorem weightedExact (n : Nat) (N : 0<n) :
    Same (sum (binTerm n N) 0 (n+1)) (power (add (atom 1) (unit n N)) n) := by
  let u := unit n N
  have A := expand u (row n) 0
  rw [rowLength] at A
  have B : Same (sum (fun k => M (power u (0+k)) (atom (coefficients (row n) k))) 0 (n+1))
      (sum (binTerm n N) 0 (n+1)) := by
    apply sumCongr
    intro k K
    simp only [Nat.zero_add,atSlot]
    have C := powerUnit n N k
    change (power u k).v*coeff n k*((Int.ofNat n)^k)=coeff n k*((power u k).d*1)
    rw [C.1,C.2,Int.one_mul,Int.mul_one]
  have C : Same (M (power u 0) (eval u ((row n).map atom))) (eval u ((row n).map atom)) := by
    simp [power,Same,RealLinear.mul,atom]
  exact same_trans (same_trans B.symm A.symm) (same_trans C (PascalHorner0405.exact u n))

private theorem powerRecode {h g : Value} (S : Same h g) (m : Nat) :
    Same (power h (m+1)) (CompoundingPowers0400.power g m) := by
  induction m with
  | zero =>
    exact same_trans (by simp [power,Same,RealLinear.mul,atom]) S
  | succ m I => exact prod S I

theorem compoundExact (m : Nat) :
    Same (sum (binTerm (m+1) (Nat.zero_lt_succ _)) 0 (m+2))
      (CompoundingHeight0400.compound m) := by
  apply same_trans (weightedExact (m+1) (Nat.zero_lt_succ _))
  apply powerRecode
  simp [Same,unit,add,AdjacentSplice.plus,atom,CompoundingRectangle0400.step,Int.add_mul]

theorem finite (m : Nat) :
    let D := add (partialSum (m+2)) (neg (CompoundingHeight0400.compound (m+1)))
    le (atom 0) D ∧ le D (upper (m+2) (Nat.zero_lt_succ _)) := by
  dsimp only
  have H := CompoundingAggregate0410.whole (n:=m+2) (Nat.zero_lt_succ _) m
  have R := compoundExact (m+1)
  have Z := carryAdd (show Same (partialSum (m+2)) (partialSum (m+2)) from rfl)
    (show Same (neg _) (neg _) from by
      simpa only [Same,neg,Int.neg_mul] using congrArg (fun v : Int => -v) R)
  exact ⟨carryLe rfl Z H.1,carryLe Z rfl H.2⟩

#print axioms finite
end CoefficientPole.CompoundingBinomial0410

