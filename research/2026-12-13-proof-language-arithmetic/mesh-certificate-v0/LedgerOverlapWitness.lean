import LedgerCrossLayoutCheck
set_option autoImplicit false
namespace LedgerOverlapWitness
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open ArbitraryTag (Table)
open LedgerCrossLayoutCheck (pair check sameExtent extent_iff rawMass allBefore)
open SignedOrderCore

inductive Found (f : Nat → Bool) (n : Nat) where
  | all (law : ∀ i,i<n → f i=true)
  | first (i : Nat) (size : i<n) (bad : f i=false) (earlier : ∀ j,j<i → f j=true)

def scan (f : Nat → Bool) : (n : Nat) → Found f n
  | 0 => .all (fun i h=>False.elim (Nat.not_lt_zero _ h))
  | n+1 =>
    match scan f n with
    | .all h =>
      if e : f n=true then .all (fun i k=>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with
        | .inl iEq => iEq.symm ▸ e
        | .inr iLt => h i iLt)
      else .first n (Nat.lt_succ_self _) (by
        cases eq : f n with
        | false => rfl
        | true => exact False.elim (e eq)) h
    | .first i lt b e => .first i (Nat.lt_trans lt (Nat.lt_succ_self _)) b e
termination_by structural n => n

private theorem andTrue {a b : Bool} (l : a=true) (r : b=true) : (a && b)=true := by
  rw [l]
  exact r

private theorem all_true {f : Nat → Bool} {n : Nat} (h : ∀ i,i<n → f i=true) :
    allBefore f n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact andTrue (ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self _)))) (h n (Nat.lt_succ_self _))

variable {G H : Value → Value → Prop} {p q : Native}

theorem actual_bad (A : Table G p) (B : Table H q) (i j : Nat)
    (h : pair A B i j=false) :
    0<rawMass p q i j ∧ A.val i*B.S≠B.val j*A.S := by
  unfold pair at h
  split at h
  · next pos =>
    refine ⟨pos,fun e=>?_⟩
    rw [decide_eq_true e] at h
    exact Bool.noConfusion h
  exact Bool.noConfusion h

inductive Report (A : Table G p) (B : Table H q) where
  | accepted (proof : check A B=true)
  | extentMismatch (proof : sameExtent p q=false)
  | firstMismatch (span : SameInterval p q)
      (i j : Nat) (ir : i<p.last) (jr : j<q.last)
      (overlap : 0<rawMass p q i j) (disagree : A.val i*B.S≠B.val j*A.S)
      (earlierRow : ∀ a,a<i → ∀ b,b<q.last → pair A B a b=true)
      (earlierCell : ∀ b,b<j → pair A B i b=true)

def diagnose (A : Table G p) (B : Table H q) : Report A B :=
  match e : sameExtent p q with
  | false => .extentMismatch e
  | true =>
    let rows := fun i=>allBefore (pair A B i) q.last
    match scan rows p.last with
    | .all h => .accepted (andTrue e (all_true h))
    | .first i ii bad earlier =>
      match scan (pair A B i) q.last with
      | .all no =>
        False.elim (Bool.noConfusion (bad.symm.trans (all_true no)))
      | .first j jj err before =>
        .firstMismatch (extent_iff.mp e) i j ii jj (actual_bad A B i j err).1
          (actual_bad A B i j err).2
          (fun a ai b bq => by
            have one (f : Nat → Bool) (n : Nat) (e : allBefore f n=true) (i : Nat) (hi : i<n) : f i=true := by
              induction n with
              | zero => exact False.elim (Nat.not_lt_zero _ hi)
              | succ n ih =>
                have halves : allBefore f n=true ∧ f n=true := by
                  change (allBefore f n && f n)=true at e
                  cases l : allBefore f n with
                  | false => rw [l] at e; exact False.elim (Bool.noConfusion e)
                  | true => rw [l] at e; exact ⟨rfl,e⟩
                cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
                | inl ie => exact ie.symm ▸ halves.2
                | inr il => exact ih halves.1 il
            exact one _ _ (earlier a ai) b bq) before

/-- Projection of the dependent diagnosis for callers who only need the
    pair address. None distinguishes neither a bad extent nor success. -/
def witness {A : Table G p} {B : Table H q} : Report A B → Option (Nat×Nat)
  | .firstMismatch _ i j _ _ _ _ _ _ => some (i,j)
  | _ => none

theorem returned {A : Table G p} {B : Table H q}
    (r : Report A B) (i j : Nat) (h : witness r=some (i,j)) :
    SameInterval p q ∧ i<p.last ∧ j<q.last ∧ 0<rawMass p q i j ∧
    A.val i*B.S≠B.val j*A.S ∧
    (∀ a,a<i → ∀ b,b<q.last → pair A B a b=true) ∧
    (∀ b,b<j → pair A B i b=true) := by
  cases r with
  | accepted => exact False.elim (Option.noConfusion h)
  | extentMismatch => exact False.elim (Option.noConfusion h)
  | firstMismatch s a b l r z d e f =>
    have h' : (a,b)=(i,j) := Option.some.inj h
    have x := congrArg Prod.fst h'
    have y := congrArg Prod.snd h'
    change a=i at x
    change b=j at y
    subst i
    subst j
    exact ⟨s,l,r,z,d,e,f⟩

namespace Pulse
open LedgerCheckerTagGap (L R)
theorem first_cell : witness (diagnose L R)=some (0,0) := by decide
#print axioms first_cell
end Pulse
#print axioms scan
#print axioms actual_bad
#print axioms diagnose
#print axioms returned
end LedgerOverlapWitness
