import CompletedConvergenceAlias0110
set_option autoImplicit false
namespace CoefficientPole.FactorialSeries0405
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy)
open AdjacentSplice (Same)
open EndpointMotion (add)
open MovingWindow (atom)
open RealLinear (mul)
open SignedOrderCore (weak)
open WindowSlope (le)
open CutAudit (lt)

def fact : Nat → Int
  | 0 => 1
  | n+1 => Int.ofNat (n+1)*fact n

def num : Nat → Int
  | 0 => 1
  | n+1 => Int.ofNat (n+1)*num n+1

theorem factPos (n : Nat) : 0<fact n := by
  induction n with
  | zero => decide
  | succ n I => exact Int.mul_pos (SignedOrderCore.positive n) I

def term (n : Nat) : Value := ⟨1,fact n,factPos n⟩
def partialSum (n : Nat) : Value := ⟨num n,fact n,factPos n⟩

theorem zero : partialSum 0=atom 1 := rfl

theorem step (n : Nat) : Same (partialSum (n+1)) (add (partialSum n) (term (n+1))) := by
  change (Int.ofNat (n+1)*num n+1)*(fact n*(Int.ofNat (n+1)*fact n)) =
    (num n*(Int.ofNat (n+1)*fact n)+1*fact n)*(Int.ofNat (n+1)*fact n)
  simp only [Int.one_mul,Int.add_mul]
  ac_rfl

/-- Difference numerator, computed without a GCD reduction or a real limit. -/
def defect (n m : Nat) : Int := num m*fact n-num n*fact m

theorem defectStep (n m : Nat) : defect n (m+1)=Int.ofNat (m+1)*defect n m+fact n := by
  change (Int.ofNat (m+1)*num m+1)*fact n-num n*(Int.ofNat (m+1)*fact m) =
    Int.ofNat (m+1)*(num m*fact n-num n*fact m)+fact n
  simp only [Int.add_mul,Int.mul_sub,Int.one_mul,Int.mul_assoc]
  rw [Int.mul_left_comm (num n) (Int.ofNat (m+1))]
  omega

/-- One exact bound for every finite tail. In unscaled form it reads
    (n(S_m-S_n)\le 1/n!-1/m!\). -/
theorem finiteTail (n m : Nat) (H : n≤m) :
    0≤defect n m ∧ Int.ofNat n*defect n m≤fact m-fact n := by
  induction m with
  | zero =>
    have E : n=0 := Nat.eq_zero_of_le_zero H
    subst n
    simp [defect]
  | succ m I =>
    by_cases E : n=m+1
    · subst n
      simp [defect]
    have N : n≤m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne H E)
    obtain ⟨L,U⟩ := I N
    have P : 0<Int.ofNat (m+1) := SignedOrderCore.positive m
    have X := Int.mul_nonneg (weak P) L
    have Y := Int.mul_le_mul_of_nonneg_left U (weak P)
    have H' : Int.ofNat n ≤ Int.ofNat m := Int.ofNat_le.mpr N
    have Z := Int.mul_le_mul_of_nonneg_right H' (weak (factPos n))
    have Cast : Int.ofNat (m+1)=Int.ofNat m+1 := rfl
    rw [defectStep,Int.mul_add,Int.mul_left_comm (Int.ofNat n),show fact (m+1)=
      Int.ofNat (m+1)*fact m from rfl]
    constructor
    · exact Int.add_nonneg X (weak (factPos n))
    · apply Int.le_trans (Int.add_le_add Y Z)
      have E : Int.ofNat (m+1)*(fact m-fact n)+Int.ofNat m*fact n =
          Int.ofNat (m+1)*fact m-fact n := by
        simp only [Cast,Int.mul_sub,Int.add_mul,Int.one_mul]
        omega
      rw [E]
      exact Int.le_refl _

def name : Family := fun i w => w=partialSum i

theorem supply : Supply name := by
  intro i
  exact ⟨partialSum i,i,Nat.le_refl _,rfl⟩

theorem tailNear {n m : Nat} (NM : n≤m) {j : Int} (J : 0<j) (K : j≤Int.ofNat n) :
    MovingWindow.Near j (partialSum n) (partialSum m) := by
  obtain ⟨L,U⟩ := finiteTail n m NM
  have P : 0<fact n := factPos n
  have Q : 0<fact m := factPos m
  constructor
  · intro B
    change fact n*fact m ≤ j*defect n m at B
    have E := Int.mul_le_mul_of_nonneg_right K L
    have T : 1≤fact n := Int.add_one_le_iff.mpr P
    have R := Int.mul_le_mul_of_nonneg_right T (weak Q)
    rw [Int.one_mul] at R
    exact Int.not_lt.mpr (Int.le_trans R (Int.le_trans B E))
      (show Int.ofNat n*defect n m<fact m from Int.lt_of_le_of_lt U (by omega))
  · intro B
    have H := RelationalTail.pos J B
    change num m*fact n < num n*fact m at H
    unfold defect at L
    omega

theorem cauchy : Cauchy name := by
  intro j J
  refine ⟨j.toNat,?_⟩
  intro x y X Y Q
  obtain ⟨i,I,E⟩ := X
  obtain ⟨l,L,F⟩ := Y
  change x=partialSum i at E
  change y=partialSum l at F
  subst x
  subst y
  have Ji : j≤Int.ofNat i := by
    rw [Int.ofNat_eq_coe,←Int.toNat_of_nonneg (weak J)]
    exact Int.ofNat_le.mpr I
  have Jl : j≤Int.ofNat l := by
    rw [Int.ofNat_eq_coe,←Int.toNat_of_nonneg (weak J)]
    exact Int.ofNat_le.mpr L
  rcases Nat.le_total i l with H|H
  · exact (tailNear H J Ji).2 Q
  · exact (tailNear H J Jl).1 Q

theorem tends : CoefficientPole.CompletedConvergenceAlias0110.Converges
    (fun m => NamedGraph.constant (partialSum m)) name := by
  intro j J
  obtain ⟨d,D⟩ := cauchy j J
  refine ⟨d,fun m M => ⟨d,?_⟩⟩
  intro x y X Y
  obtain ⟨_,_,rfl⟩ := X
  have P : Late name d (partialSum m) := ⟨m,M,rfl⟩
  exact ⟨D _ _ Y P,D _ _ P Y⟩

#print axioms cauchy
#print axioms tends

#print axioms step
#print axioms finiteTail
end CoefficientPole.FactorialSeries0405

