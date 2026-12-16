import FinitePascal0405
set_option autoImplicit false
namespace CoefficientPole.CompoundingSlotError0410
open ModulusZone (Value)
open AdjacentSplice (Same)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (le)
open FactorialSeries0405 (fact factPos term)
open FallingWeight0405 (fall triangle)
open FinitePascal0405 (coeff)
open SignedOrderCore (weak)
def binTerm (n : Nat) (N : 0<n) (k : Nat) : Value :=
  ⟨coeff n k,(Int.ofNat n)^k,Int.pow_pos (Int.ofNat_lt.mpr N)⟩

def delta (n : Nat) (N : 0<n) (k : Nat) : Value :=
  add (term k) (neg (binTerm n N k))

def cap (n : Nat) (N : 0<n) (k : Nat) : Value :=
  ⟨1,Int.ofNat n*fact k,Int.mul_pos (Int.ofNat_lt.mpr N) (factPos k)⟩

theorem twoSlots (n : Nat) (N : 0<n) :
    Same (delta n N 0) (atom 0) ∧ Same (delta n N 1) (atom 0) := by
  have A := FinitePascal0405.factorialCoeff n 0
  have B := FinitePascal0405.factorialCoeff n 1
  change 1*coeff n 0=1 at A
  change 1*coeff n 1=Int.ofNat (n-0)*1 at B
  simp only [Int.one_mul,Int.mul_one,Nat.sub_zero] at A B
  exact ⟨by simp [delta,term,binTerm,Same,neg,atom,add,AdjacentSplice.plus,fact,A],
    by simp [delta,term,binTerm,Same,neg,atom,add,AdjacentSplice.plus,fact,B,Int.pow_succ,Int.add_right_neg]⟩

private theorem triangleBound (k : Nat) :
    triangle (k+2) ≤ Int.ofNat (k+2)*Int.ofNat (k+1) := by
  induction k with
  | zero => decide
  | succ k I =>
    have E : Int.ofNat (k+1+2)=Int.ofNat (k+2)+1 := rfl
    have F : Int.ofNat (k+1+1)=Int.ofNat (k+1)+1 := rfl
    change triangle (k+2)+Int.ofNat (k+2) ≤ Int.ofNat (k+1+2)*Int.ofNat (k+1+1)
    have R : Int.ofNat (k+1+2)*Int.ofNat (k+1+1)=
        (Int.ofNat (k+2)+1)*(Int.ofNat (k+1)+1) := Eq.trans (congrArg (fun a : Int => a*Int.ofNat (k+1+1)) E)
          (congrArg (fun b : Int => (Int.ofNat (k+2)+1)*b) F)
    rw [R]
    simp only [Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
    have K : 0≤Int.ofNat (k+1) := Int.ofNat_le.mpr (Nat.zero_le _)
    omega

theorem nonneg (n : Nat) (N : 0<n) (k : Nat) : le (atom 0) (delta n N k) := by
  have H := (FallingWeight0405.bounds n k).2
  rw [←FinitePascal0405.factorialCoeff] at H
  change 0*(fact k*(Int.ofNat n)^k) ≤ (1*(Int.ofNat n)^k+(-(coeff n k))*fact k)*1
  simp only [Int.zero_mul,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_comm (coeff n k)]
  omega

/-- For slot k+2 the loss from a finite compound is at most 1/(n*k!).
    Slots 0 and 1 are exact. -/
theorem bounded (n : Nat) (N : 0<n) (k : Nat) : le (delta n N (k+2)) (cap n N k) := by
  let u := Int.ofNat n
  let w := u^(k+2)
  let f := fact (k+2)
  let c := coeff n (k+2)
  let a := fact k
  let b := Int.ofNat (k+2)*Int.ofNat (k+1)
  have PP : 0<w := (binTerm n N (k+2)).pos
  have PA := factPos k
  have B : f=b*a := by
    change Int.ofNat (k+2)*(Int.ofNat (k+1)*fact k)=
      (Int.ofNat (k+2)*Int.ofNat (k+1))*fact k
    exact (Int.mul_assoc _ _ _).symm
  have H := FallingWeight0405.deficit n (k+2)
  rw [←FinitePascal0405.factorialCoeff] at H
  change u*(w-f*c)≤triangle (k+2)*w at H
  have D := Int.le_trans H (Int.mul_le_mul_of_nonneg_right (triangleBound k) (weak PP))
  have T := Int.mul_le_mul_of_nonneg_right D (weak PA)
  change ((1*w+(-c)*f)*(u*a)) ≤ 1*(f*w)
  rw [Int.one_mul,Int.one_mul,Int.neg_mul,←Int.sub_eq_add_neg,B]
  rw [Int.mul_comm c,←B]
  have E : (w-f*c)*(u*a)=(u*(w-f*c))*a := by ac_rfl
  rw [E]
  rw [Int.mul_right_comm b w a,←B] at T
  exact T

#print axioms bounded
end CoefficientPole.CompoundingSlotError0410

