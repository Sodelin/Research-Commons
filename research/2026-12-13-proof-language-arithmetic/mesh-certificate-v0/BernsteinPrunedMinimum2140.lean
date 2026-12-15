import BernsteinLeafScale2120
set_option autoImplicit false
namespace CoefficientPole.BernsteinPrunedMinimum2140
open BernsteinLeafMinimum (rowMin rowMin_iff leafMin leafCheck_iff)
open BernsteinSplitGeneric2040 (left right)
open BernsteinLeafScale2120 (leafProp)

def scale (d n : Nat) : Int := ((2:Int)^d)^n

theorem scale_pos (d n : Nat) : 0 < scale d n :=
  Int.pow_pos (Int.pow_pos (by decide))

theorem floor_of (d n : Nat) (c : Nat → Int) (L : Int) (H : L ≤ rowMin c d) :
    scale d n * L ≤ leafMin d n c :=
  (leafCheck_iff _ _ _ _).mp (leafProp d n L c ((rowMin_iff c d).mp H))

theorem row_floor (d n : Nat) (c : Nat → Int) :
    scale d n * rowMin c d ≤ leafMin d n c :=
  floor_of d n c _ (Int.le_refl _)

theorem endpoint (d n : Nat) (c : Nat → Int) :
    leafMin d n c ≤ scale d n * c 0 := by
  induction n generalizing c with
  | zero =>
    change rowMin c d ≤ 1*c 0
    rw [Int.one_mul]
    exact (rowMin_iff c d).mp (Int.le_refl _) 0 (Nat.zero_le _)
  | succ n IH =>
    rw [leafMin]
    apply Int.le_trans (Int.min_le_left _ _) (Int.le_trans (IH _) _)
    have E : left d c 0 = (2:Int)^d * c 0 := rfl
    rw [E, scale, scale, Int.pow_succ, Int.mul_assoc]
    exact Int.le_refl _

/-- Threshold in final leaf units, with acceptance and rejection at internal nodes. -/
def threshold (d : Nat) (L : Int) : Nat → (Nat → Int) → Bool
  | 0,c => decide (L ≤ rowMin c d)
  | n+1,c =>
    if L ≤ scale d (n+1) * rowMin c d then true
    else if scale d (n+1) * c 0 < L then false
    else threshold d L n (left d c) && threshold d L n (right d c)

theorem threshold_iff (d n : Nat) (c : Nat → Int) (L : Int) :
     threshold d L n c = true ↔ L ≤ leafMin d n c := by
  induction n generalizing c with
  | zero => simp only [threshold, decide_eq_true_eq, leafMin]
  | succ n IH =>
    rw [threshold]
    split
    · next H =>
      exact ⟨fun _ => Int.le_trans H (row_floor d (n+1) c), fun _ => rfl⟩
    · split
      · next H =>
        constructor
        · intro F
          contradiction
        · intro H1
          exact False.elim ((Int.not_lt.mpr (Int.le_trans H1 (endpoint d (n+1) c))) H)
      · rw [Bool.and_eq_true, IH, IH, leafMin, Int.le_min]

/-- Exact minimum: if the endpoint reaches the lower bound, skip both branches.
Otherwise obtain the left minimum and skip the right subtree when its root bound suffices. -/
def prunedMin (d : Nat) : Nat → (Nat → Int) → Int
  | 0,c => rowMin c d
  | n+1,c =>
    if rowMin c d = c 0 then scale d (n+1) * c 0
    else
      let l := prunedMin d n (left d c)
      let r := right d c
      if l ≤ scale d n * rowMin r d then l
      else min l (prunedMin d n r)

theorem prunedMin_exact (d n : Nat) (c : Nat → Int) :
    prunedMin d n c = leafMin d n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n IH =>
    rw [prunedMin]
    split
    · next H =>
      apply Int.le_antisymm
      · rw [← H]
        exact row_floor d (n+1) c
      · exact endpoint d (n+1) c
    · simp only [IH, leafMin]
      split
      · next H =>
        exact (Int.min_eq_left (Int.le_trans H (row_floor d n (right d c)))).symm
      · rfl

/-- Carry the best witnessed upper bound through both branches; neither branch is mandatory. -/
def cappedMin (d : Nat) : Nat → (Nat → Int) → Int → Int
  | 0,c,cap => min cap (rowMin c d)
  | n+1,c,cap =>
    let b := min cap (scale d (n+1)*c 0)
    if b ≤ scale d (n+1)*rowMin c d then b
    else cappedMin d n (right d c) (cappedMin d n (left d c) b)

theorem cappedMin_exact (d n : Nat) (c : Nat → Int) (cap : Int) :
    cappedMin d n c cap = min cap (leafMin d n c) := by
  induction n generalizing c cap with
  | zero => rfl
  | succ n IH =>
    let b := min cap (scale d (n+1)*c 0)
    have E : min b (leafMin d (n+1) c) = min cap (leafMin d (n+1) c) := by
      change min (min cap (scale d (n+1)*c 0)) _ = _
      rw [Int.min_assoc, Int.min_eq_right (endpoint d (n+1) c)]
    rw [← E]
    change (if b ≤ scale d (n+1)*rowMin c d then b
      else cappedMin d n (right d c) (cappedMin d n (left d c) b)) = _
    split
    · next H =>
      exact (Int.min_eq_left (Int.le_trans H (row_floor d (n+1) c))).symm
    · rw [IH, IH, Int.min_assoc, leafMin]

def incumbentMin (d n : Nat) (c : Nat → Int) : Int :=
  cappedMin d n c (scale d n*c 0)

theorem incumbentMin_exact (d n : Nat) (c : Nat → Int) :
    incumbentMin d n c = leafMin d n c := by
  rw [incumbentMin, cappedMin_exact, Int.min_eq_right (endpoint d n c)]

#print axioms cappedMin_exact
#print axioms incumbentMin_exact

/-- Rational normalized threshold m/q, with positive denominator q. -/
def normalizedThreshold (d n : Nat) (c : Nat → Int) (m q : Int) : Bool :=
  threshold d (BernsteinCeil.least (m * scale d n) q) n c

theorem normalizedThreshold_iff (d n : Nat) (c : Nat → Int) (m q : Int) (Q : 0 < q) :
    normalizedThreshold d n c m q = true ↔ m * scale d n ≤ q * leafMin d n c := by
  rw [normalizedThreshold, threshold_iff, BernsteinCeil.least_iff Q, Int.mul_comm (leafMin d n c) q]

def sample (i : Nat) : Int :=
  match i with
  | 0 => 2
  | 1 => -1
  | _ => 8

/-- This mixed-sign, degree-two row cuts off the root right subtree at every positive depth. -/
theorem sample_prunes_right (n : Nat) :
    prunedMin 2 (n+1) sample = prunedMin 2 n (left 2 sample) := by
  have N : rowMin sample 2 ≠ sample 0 := by decide
  have R : rowMin (right 2 sample) 2 = left 2 sample 0 := by decide
  have H : prunedMin 2 n (left 2 sample) ≤ scale 2 n * rowMin (right 2 sample) 2 := by
    rw [prunedMin_exact, R]
    exact endpoint 2 n (left 2 sample)
  simp only [prunedMin, if_neg N, if_pos H]

example : prunedMin 2 2 sample = 20 := by decide
example : normalizedThreshold 2 2 sample 5 4 = true := by decide
example : normalizedThreshold 2 2 sample 21 16 = false := by decide

#print axioms sample_prunes_right
#print axioms floor_of
#print axioms endpoint
#print axioms threshold_iff
#print axioms prunedMin_exact
#print axioms normalizedThreshold_iff
end CoefficientPole.BernsteinPrunedMinimum2140
