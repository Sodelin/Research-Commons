import TaggedSplit
import PairArithmetic
set_option autoImplicit false
namespace NarrowGrid
open TaggedSplit

-- For each consecutive cell, supply a lower endpoint for a value band
-- of uniform width w. Both atomic endpoints must satisfy the band.
def Window (f low : Nat → Int) (w : Int) (n : Nat) : Prop :=
  ∀ i, i<n →
    low i≤f i ∧ f i≤low i+w ∧ low i≤f (i+1) ∧ f (i+1)≤low i+w

private theorem peel (a b : Int) : a+b-a=b := by
  rw [PairArithmetic.comm a b,Int.sub_eq_add_neg,PairArithmetic.asc,
      PairArithmetic.inverse,Int.add_zero]

private theorem cell (f low : Nat → Int) (w : Int) (i n : Nat)
    (h : Window f low w n) (hi : i<n) :
    Tagged f i (i+1) (f i) w := by
  have j := h i hi
  have b : ∀ k, i≤k → k≤i+1 → low i≤f k ∧ f k≤low i+w := by
    intro k a q
    rcases Nat.lt_or_eq_of_le q with h' | h'
    · have e : k=i := Nat.le_antisymm (Nat.le_of_lt_succ h') a
      exact e.symm ▸ ⟨j.1,j.2.1⟩
    · exact h'.symm ▸ ⟨j.2.2.1,j.2.2.2⟩
  have q := Tagged.cell i (i+1) i (low i) (low i+w)
    (Nat.le_refl _) (Nat.le_succ _) b
  rw [Int.natCast_succ,peel,Int.one_mul,peel,Int.one_mul] at q
  exact q

theorem grid (f low : Nat → Int) (w : Int) (n : Nat)
    (h : Window f low w n) :
    Tagged f 0 n (ticks f n) ((n:Int)*w) := by
  induction n with
  | zero =>
    have q := Tagged.cell 0 0 0 (f 0) (f 0) (Nat.le_refl _) (Nat.le_refl _) (by
      intro k a b
      have e : k=0 := Nat.eq_zero_of_le_zero b
      rw [e]
      have z (x : Int) : x≤x := Eq.mpr (congrArg Int.NonNeg (PairArithmetic.diag x)) (Int.NonNeg.mk 0)
      exact ⟨z _,z _⟩)
    rw [PairArithmetic.diag,PairArithmetic.zeroTimes,PairArithmetic.zeroTimes] at q
    change Tagged f 0 0 0 (0*w)
    rw [PairArithmetic.zeroTimes]
    exact q
  | succ n ih =>
    have q := Tagged.split (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _))))
      (cell f low w n (n+1) h (Nat.lt_succ_self _))
    change Tagged f 0 (n+1) (ticks f n+f n) (Int.ofNat (n+1)*w)
    rw [PairArithmetic.next]
    exact q

-- Strict comparison survives positive repetition. Keep one unit of
-- strictness from the final copy; the others need only weak comparison.
private theorem self (x : Int) : x ≤ x :=
  Eq.mpr (congrArg Int.NonNeg (PairArithmetic.diag x)) (Int.NonNeg.mk 0)

private theorem unit (x : Int) : x ≤ x+1 := by
  change Int.NonNeg (x+1-x)
  rw [peel]
  exact Int.NonNeg.mk 1

private theorem repeated {x y : Int} (h : x < y) (n : Nat) :
    Int.ofNat n*x ≤ Int.ofNat n*y := by
  have weak : x ≤ y := by
    have q := PairArithmetic.orderJoin (unit x) (show x+1 ≤ y from h)
    change Int.NonNeg (y-x)
    change Int.NonNeg ((x+1+y)-(x+(x+1))) at q
    rw [PairArithmetic.comm x (x+1),←PairArithmetic.subJoin,
        PairArithmetic.diag,PairArithmetic.comm 0,Int.add_zero] at q
    exact q
  induction n with
  | zero =>
    change 0*x ≤ 0*y
    rw [PairArithmetic.zeroTimes,PairArithmetic.zeroTimes]
    exact self _
  | succ n ih =>
    rw [PairArithmetic.next,PairArithmetic.next]
    exact PairArithmetic.orderJoin ih weak

theorem repeatStrict {x y : Int} (h : x < y) {n : Nat} (hn : 0 < n) :
    Int.ofNat n*x < Int.ofNat n*y := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ n =>
    rw [PairArithmetic.next,PairArithmetic.next]
    change Int.ofNat n*x+x+1 ≤ Int.ofNat n*y+y
    rw [PairArithmetic.asc]
    exact PairArithmetic.orderJoin (repeated h n) h

-- On the normalized unit interval, n equal cells and integer ordinate
-- stock S give joint denominator n*S. The factor n cancels in the error:
-- local precision at ordinate stock S supplies the whole-grid budget.
theorem normalized (f low : Nat → Int) (w m S : Int) (n : Nat)
    (hn : 0<n) (h : Window f low w n) (precision : 3*m*w<S) :
    TaggedSplit.Tail 0 n (ticks f n) ((n:Int)*w) ((n:Int)*S) f m := by
  refine ⟨grid f low w n h,?_⟩
  have t := repeatStrict precision hn
  rw [PairArithmetic.timesComm (3*m) w, PairArithmetic.natTimes,
      PairArithmetic.timesComm (Int.ofNat n*w)] at t
  exact t

-- A supplied modulus chooses an actual uniform grid and the ordinate
-- precision witness. Its stock has a rational interpretation because
-- both stock factors are positive.
structure Plan (sample lower : Nat → Int → Nat → Int) where
  choose : (m : Nat) → {np : Nat × Int × Int //
    0<np.1 ∧ 0<np.2.1 ∧
    Window (sample np.1 np.2.1) (lower np.1 np.2.1) np.2.2 np.1 ∧
    3*(Int.ofNat (m+1))*np.2.2<np.2.1}

theorem at_every_precision {sample lower : Nat → Int → Nat → Int}
    (p : Plan sample lower) (m : Nat) :
    let d := (p.choose m).val;
    0<d.1 ∧ 0<d.2.1 ∧
    TaggedSplit.Tail 0 d.1 (ticks (sample d.1 d.2.1) d.1)
      ((d.1:Int)*d.2.2) ((d.1:Int)*d.2.1) (sample d.1 d.2.1) (Int.ofNat (m+1)) :=
  let d := p.choose m
  ⟨d.property.1, d.property.2.1,
   normalized _ _ _ _ _ _ d.property.1 d.property.2.2.1 d.property.2.2.2⟩

-- Independent nonconstant fixture: physical x=i/n and ordinate
-- stock n, so samples are the identity density on the unit interval.
def identitySample (_ : Nat) (_ : Int) (i : Nat) : Int := Int.ofNat i

def identityPlan : Plan identitySample identitySample := by
  refine ⟨fun m => ?_⟩
  let n : Nat := 3*(m+1)+1
  refine ⟨(n,(n:Int),1), ?_⟩
  refine ⟨Nat.zero_lt_succ _, (show (0:Int)<Int.ofNat n from ?_), ?_, ?_⟩
  · change 0+1 ≤ Int.ofNat (3*(m+1))+1
    refine PairArithmetic.orderJoin (show (0:Int) ≤ Int.ofNat (3*(m+1)) from ?_) (self _)
    change Int.NonNeg (Int.ofNat (3*(m+1))-0)
    change Int.NonNeg (Int.ofNat (3*(m+1))+0)
    rw [Int.add_zero]
    exact Int.NonNeg.mk _
  · intro i hi
    dsimp only [identitySample]
    have e : Int.ofNat (i+1)=Int.ofNat i+1 := rfl
    rw [e]
    exact ⟨self _, unit _, unit _, self _⟩
  · change 3 * Int.ofNat (m+1) * 1 < (n:Int)
    rw [PairArithmetic.timesComm _ 1,Int.one_mul]
    exact self _

#print axioms repeatStrict
#print axioms identityPlan
#print axioms at_every_precision
#print axioms grid
#print axioms normalized
end NarrowGrid
