import BernsteinEndpointPrune2140
import BernsteinUnscaledFTC2135
set_option autoImplicit false
namespace CoefficientPole.BernsteinExactPrunedGate2140
open BernsteinSplitGeneric2040 (left right)
open BernsteinLeafMinimum (leafMin)
open BernsteinMarginReadout2135 (stock)

theorem leafEnds (d n : Nat) (c : Nat → Int) :
    leafMin d n c ≤ stock d n*c 0 ∧ leafMin d n c ≤ stock d n*c d := by
  induction n generalizing c with
  | zero =>
    have get := (BernsteinLeafMinimum.rowMin_iff c d).mp (Int.le_refl _)
    simpa only [leafMin,stock,Int.pow_zero,Int.one_mul] using ⟨get 0 (Nat.zero_le _),get d (Nat.le_refl _)⟩
  | succ n ih =>
    have A := (ih (left d c)).1
    have B := (ih (right d c)).2
    rw [BernsteinEndpointPrune2140.firstChild] at A
    rw [BernsteinEndpointPrune2140.lastChild] at B
    change min (leafMin d n (left d c)) (leafMin d n (right d c)) ≤ _ ∧ _
    constructor
    · change _ ≤ stock d (n+1)*c 0
      unfold stock at A ⊢
      rw [Int.pow_succ,Int.mul_assoc]
      exact Int.le_trans (Int.min_le_left _ _) A
    · change _ ≤ stock d (n+1)*c d
      unfold stock at B ⊢
      rw [Int.pow_succ,Int.mul_assoc]
      exact Int.le_trans (Int.min_le_right _ _) B

def gate (d : Nat) (l : Int) : Nat → (Nat → Int) → Bool
  | 0,c => BernsteinLower2110.checkLower l c d
  | n+1,c =>
    if l≤stock d (n+1)*c 0 ∧ l≤stock d (n+1)*c d then
      if l≤stock d (n+1)*BernsteinLeafMinimum.rowMin c d then true
      else gate d l n (left d c) && gate d l n (right d c)
    else false

theorem exact (d n : Nat) (l : Int) (c : Nat → Int) :
    gate d l n c=true ↔ l≤leafMin d n c := by
  induction n generalizing c with
  | zero => exact BernsteinLeafMinimum.leafCheck_iff d 0 l c
  | succ n ih =>
    unfold gate
    split
    · split
      · next H =>
        simp only [true_iff]
        have A := (BernsteinLeafMinimum.rowMin_iff c d).mp (Int.le_refl _)
        have L := BernsteinLeafScale2120.leafProp d (n+1) (BernsteinLeafMinimum.rowMin c d) c A
        have E := (BernsteinLeafMinimum.leafCheck_iff _ _ _ _).mp L
        exact Int.le_trans H E
      · rw [Bool.and_eq_true,ih,ih]
        exact Int.le_min.symm
    · next H =>
      simp only [Bool.false_eq_true, false_iff]
      intro T
      have E := leafEnds d (n+1) c
      exact H ⟨Int.le_trans T E.1,Int.le_trans T E.2⟩

#print axioms exact
end CoefficientPole.BernsteinExactPrunedGate2140
