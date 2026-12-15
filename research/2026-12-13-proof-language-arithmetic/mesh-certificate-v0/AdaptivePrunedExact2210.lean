import HybridExact2205
set_option autoImplicit false
namespace CoefficientPole.AdaptivePrunedExact2210
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (le)
open HybridExact2205 (precheck SafeFTC)

def first (test : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | d::ds => if test d then some d else first test ds

theorem first_none (test : Nat → Bool) (ds : List Nat) :
    first test ds = none ↔ ∀ d ∈ ds, test d = false := by
  induction ds with
  | nil => simp [first]
  | cons d ds ih =>
    cases E : test d <;> simp [first,E,List.forall_mem_cons,ih]

theorem first_hit (test : Nat → Bool) (ds : List Nat) (d : Nat)
    (H : first test ds = some d) :
    ∃ pre post, ds = pre ++ d::post ∧ (∀ j ∈ pre, test j=false) ∧ test d = true := by
  induction ds with
  | nil => cases H
  | cons j js ih =>
    cases E : test j
    · have J : first test js = some d := by simpa [first,E] using H
      obtain ⟨pre,post,P,F,D⟩ := ih J
      exact ⟨j::pre,post,by rw [P]; rfl,by simp only [List.forall_mem_cons]; exact ⟨E,F⟩,D⟩
    · have J : j = d := by simpa [first,E] using H
      subst d
      exact ⟨[],js,rfl,by simp,E⟩

def doubling (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: doubling (if start=0 then 1 else 2*start) n

inductive Result where
  | prunedAt (depth : Nat)
  | raw (r : ExecutableRawDecision.Result)

def Meaning (p : Row) (a b : Value) : Result → Prop
  | .prunedAt _ => ∃ k, SafeFTC p a b k
  | .raw r => HybridExact2205.Meaning p a b (.raw r)

def run (p : Row) (a b : Value) (O : le a b) (ds : List Nat) : {r : Result // Meaning p a b r} :=
  match H : first (precheck p a b O) ds with
  | some d =>
    ⟨.prunedAt d,HybridExact2205.certPrefix p a b O d (by obtain ⟨_,_,_,_,T⟩ := first_hit _ _ _ H; exact T)⟩
  | none =>
    let out := ExecutableRawDecision.run p a b O
    ⟨.raw out.val,HybridExact2205.certRaw p a b O out.val out.property⟩

theorem chosen (p : Row) (a b : Value) (O : le a b) (ds : List Nat) (d : Nat)
    (H : first (precheck p a b O) ds = some d) :
    (run p a b O ds).val = .prunedAt d :=
  by unfold run; split <;> simp_all

theorem fallback (p : Row) (a b : Value) (O : le a b) (ds : List Nat)
    (H : ∀ d ∈ ds, precheck p a b O d = false) :
    (run p a b O ds).val = .raw (ExecutableRawDecision.run p a b O).val := by
  have Z := (first_none _ _).mpr H
  unfold run
  split <;> simp_all

open BernsteinLeafMinimum (leafMin rowMin_iff)
open BernsteinLeafScale2120 (Leaves left_pos right_pos)
open BernsteinDirectScale2120 (degree controls minControl)
open DirectSignedRunner2125 (orient Output.hasGuard)

private theorem leaf_iff (d n : Nat) (c : Nat → Int) : 0<leafMin d n c ↔ Leaves d c n := by
  induction n generalizing c with
  | zero =>
    change 0 < BernsteinLeafMinimum.rowMin c d ↔ ∀ i, i≤d → 0<c i
    exact ⟨fun H i I => Int.lt_of_lt_of_le (by decide)
      ((rowMin_iff c d).mp (Int.add_one_le_of_lt H) i I),
      fun H => Int.lt_of_lt_of_le (by decide)
        ((rowMin_iff c d).mpr (fun i I => Int.add_one_le_of_lt (H i I)))⟩
  | succ n ih =>
    change 0 < min (leafMin d n _) (leafMin d n _) ↔ Leaves d _ n ∧ Leaves d _ n
    simp only [Int.lt_min,ih]

private theorem leaf_step (d n : Nat) (c : Nat → Int) :
    Leaves d c n → Leaves d c (n+1) := by
  induction n generalizing c with
  | zero => intro H; exact ⟨left_pos H,right_pos H⟩
  | succ n ih => intro H; exact ⟨ih _ H.1,ih _ H.2⟩

private theorem precheck_exact (p : Row) (a b : Value) (O : le a b)
    (W : 0<BernsteinWindow.gap a b) (n : Nat) :
    precheck p a b O n = true ↔
      0<minControl (orient p false) a b n ∨ 0<minControl (orient p true) a b n := by
  unfold precheck
  rw [if_pos W]
  unfold BernsteinPrunedRawFTC2140.run
  rw [dif_pos W]
  have P : (0<BernsteinPrunedRawFTC2140.fastMin p a b n) ↔ 0<minControl (orient p false) a b n := by
    rw [BernsteinPrunedRawFTC2140.sameMin]; rfl
  have N : (0<BernsteinPrunedRawFTC2140.fastMin (orient p true) a b n) ↔
      0<minControl (orient p true) a b n := by rw [BernsteinPrunedRawFTC2140.sameMin]
  split
  next A => exact ⟨fun _ => Or.inl (P.mp A),fun _ => rfl⟩
  next A =>
    split
    next B => exact ⟨fun _ => Or.inr (N.mp B),fun _ => rfl⟩
    next B => exact ⟨fun H => Bool.noConfusion H,fun H => (H.elim (fun C => A (P.mpr C)) (fun C => B (N.mpr C))).elim⟩

theorem persists (p : Row) (a b : Value) (O : le a b) (W : 0<BernsteinWindow.gap a b)
    {n m : Nat} (L : n≤m) (H : precheck p a b O n=true) : precheck p a b O m=true := by
  induction m with
  | zero => exact (Nat.eq_zero_of_le_zero L) ▸ H
  | succ m IH =>
    by_cases K : n≤m
    · have lift (r : Row) (E : 0<minControl r a b m) : 0<minControl r a b (m+1) :=
          (leaf_iff _ _ _).mpr (leaf_step _ _ _ ((leaf_iff _ _ _).mp E))
      exact (precheck_exact p a b O W _).mpr
        (((precheck_exact p a b O W _).mp (IH K)).imp (lift _) (lift _))
    · exact (show n=m+1 by omega) ▸ H

/-- No earlier depth than the largest scheduled one can be missed as a
    classification, though the earliest accepting depth may be skipped. -/
theorem bounded_none (p : Row) (a b : Value) (O : le a b) (W : 0<BernsteinWindow.gap a b)
    (ds : List Nat) (m : Nat) (M : m ∈ ds) (B : ∀ d ∈ ds, d≤m) :
    first (precheck p a b O) ds = none ↔ ∀ d, d≤m → precheck p a b O d=false := by
  rw [first_none]
  constructor
  · intro P d D
    cases E : precheck p a b O d
    · rfl
    · exact Bool.noConfusion ((P m M).symm.trans (persists p a b O W D E))
  · exact fun P d D => P d (B d D)

#print axioms persists
#print axioms bounded_none
example : doubling 0 5 = [0,1,2,4,8] := by decide
open MovingWindow (atom)
open AutomaticCapAudit (miss)
def linear : Row := ⟨[1,1],1,by decide⟩
example : (run linear (atom 0) (atom 1) (by decide) (doubling 0 4)).val =
    .prunedAt 0 := by rfl
-- This example avoids evaluating the legacy fallback by checking the
-- exact schedule and its first passing certificate on the canonical fixture.
#eval first (precheck miss AutomaticCapAudit.a AutomaticCapAudit.b (by decide)) (doubling 0 5)

#print axioms first_hit
#print axioms first_none
#print axioms chosen
#print axioms fallback
#print axioms run
end CoefficientPole.AdaptivePrunedExact2210
