import LedgerSweepCompatibility
import LedgerOverlapTranspose
set_option autoImplicit false
namespace LedgerSweepFirst
open ModulusZone (Value)
open CoordinateStocks (Native)
open ArbitraryTag (Table)
open LedgerOverlapSweepClean (sweep overlaps next potential)
open LedgerCrossLayoutCheck (rawMass pair sameExtent extent_iff)
open LedgerSweepCompatibility (equalRow equal_iff firstUnequal real_mismatch checkSweep matches_nested)
open LedgerOverlapWitness (Report witness diagnose returned)
open LedgerOverlapCount (PositivePair rank rank_injective)
open SignedOrderCore

def height (z : Nat×Nat) := z.1+z.2

private theorem lower {p q : Native} {fuel i j : Nat} {z : Nat×Nat}
    (h : z∈sweep p q fuel i j) : i+j≤height z := by
  induction fuel generalizing i j with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    change z ∈ (if i<p.last ∧ j<q.last then
      if 0<rawMass p q i j then (i,j)::sweep p q fuel (next p q i j).1 (next p q i j).2
      else sweep p q fuel (next p q i j).1 (next p q i j).2 else []) at h
    have step : i+j≤(next p q i j).1+(next p q i j).2 := by
      rw [potential]; exact Nat.le_succ _
    split at h
    · split at h
      · cases h with
        | head => exact Nat.le_refl _
        | tail _ e => exact Nat.le_trans step (ih e)
      exact Nat.le_trans step (ih h)
    exact False.elim (List.not_mem_nil h)

def Ascending : List (Nat×Nat) → Prop
  | [] => True
  | x::xs => (∀ y,y∈xs → height x<height y) ∧ Ascending xs

theorem ordered (p q : Native) (fuel i j : Nat) : Ascending (sweep p q fuel i j) := by
  induction fuel generalizing i j with
  | zero => exact True.intro
  | succ fuel ih =>
    change Ascending (if i<p.last ∧ j<q.last then
      if 0<rawMass p q i j then (i,j)::sweep p q fuel (next p q i j).1 (next p q i j).2
      else sweep p q fuel (next p q i j).1 (next p q i j).2 else [])
    split
    · split
      · refine ⟨?_,ih _ _⟩
        intro z h
        have e := lower h
        rw [potential] at e
        exact e
      exact ih _ _
    exact True.intro

theorem earlier (f : Nat×Nat → Bool) (xs : List (Nat×Nat)) (a : Ascending xs)
    {z y : Nat×Nat} (h : firstUnequal f xs=some z) (v : y∈xs) (k : height y<height z) :
    f y=true := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil v)
  | cons x xs ih =>
    change (if f x=true then firstUnequal f xs else some x)=some z at h
    by_cases e : f x=true
    · rw [if_pos e] at h
      cases v with
      | head => exact e
      | tail _ v => exact ih a.2 h v
    rw [if_neg e] at h
    have eq := Option.some.inj h
    subst z
    cases v with
    | head => exact False.elim (Nat.lt_irrefl _ k)
    | tail _ k' => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (a.1 _ k')) k)

private theorem rank_lex {p q : Native} {i j k l : Nat}
    (hi : i<p.last) (hl : l<q.last) (pos : 0<rawMass p q i j) (pos' : 0<rawMass p q k l)
    (ht : i+j<k+l) : i<k ∨ (i=k ∧ j<l) := by
  cases Nat.lt_trichotomy i k with
  | inl h => exact .inl h
  | inr h =>
    cases h with
    | inl eq => exact .inr ⟨eq,Nat.lt_of_add_lt_add_left (eq ▸ ht)⟩
    | inr e =>
      have a := LedgerOverlapTranspose.ordered_pairs e hi hl pos' pos
      exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add (Nat.le_of_lt e) a) ht)

variable {G H : Value → Value → Prop} {p q : Native}

private theorem same_if_pair (A : Table G p) (B : Table H q) {i j : Nat}
    (pos : 0<rawMass p q i j) (h : pair A B i j=true) :
    A.val i*B.S=B.val j*A.S := by
  unfold pair at h
  rw [if_pos pos] at h
  exact of_decide_eq_true h

theorem reports_same {A : Table G p} {B : Table H q} (r : Report A B)
    {i j k l : Nat} (u : firstUnequal (equalRow A B) (overlaps p q)=some (i,j))
    (v : witness r=some (k,l)) : i=k ∧ j=l := by
  obtain ⟨hi,hj,pos,bad⟩ := real_mismatch A B u
  obtain ⟨_,hk,hl,pos',bad',rows,cell⟩ := returned r k l v
  have e : i+j=k+l := by
    cases Nat.lt_trichotomy (i+j) (k+l) with
    | inl lt =>
      cases rank_lex hi hl pos pos' lt with
      | inl a => exact False.elim (bad (same_if_pair A B pos (rows i a j hj)))
      | inr b =>
        obtain ⟨q,z⟩ := b
        subst k
        exact False.elim (bad (same_if_pair A B pos (cell j z)))
    | inr e =>
      cases e with
      | inl s => exact s
      | inr g =>
        have m := (LedgerOverlapSweepClean.sweep_exact (p:=p) (q:=q)).mpr ⟨hk,hl,pos'⟩
        have seen := earlier (equalRow A B) (overlaps p q) (ordered p q _ _ _) u m g
        exact False.elim (bad' ((equal_iff A B _).mp seen))
  have q := rank_injective (⟨i,j,hi,hj,pos⟩ : PositivePair p q)
    (⟨k,l,hk,hl,pos'⟩ : PositivePair p q) (Fin.ext e)
  exact ⟨congrArg PositivePair.i q,congrArg PositivePair.j q⟩

#print axioms ordered
#print axioms earlier
#print axioms reports_same
end LedgerSweepFirst
