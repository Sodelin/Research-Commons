import SuffixPanel
import SuffixPanelBound
set_option autoImplicit false

/- Simultaneous optimum. Counting slots allows repetition when a panel
   is padded to exactly k slots. A second version uses distinct words
   with *at most* k slots. The optimal witness is the same for all budgets. -/
namespace FreeProofAction.SuffixPanel
open SuffixSharp (Ready)
open SuffixWitness (Accept)
open RadixPhase (Letter)
open SuffixCount (count)
variable {r d : Body} {j k : Nat}

theorem width (s : Ready r d j) (p : Fin k → List (Letter r))
    (h : Separates s p) : count r d 0 j - 1 ≤ k := by
  have l := lower s p h
  generalize count r d 0 j = n at l ⊢
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.le_of_succ_le_succ l

theorem distinct_budget (s : Ready r d j) (k m : Nat) :
    (∃ n, n ≤ k ∧ ∃ p : Fin n → List (Letter r),
      Separates s p ∧ (∀ u v, p u = p v → u=v) ∧ (∀ u, (p u).length ≤ m)) ↔
    count r d 0 j - 1 ≤ k ∧ SuffixHorizon.length r d ≤ m := by
  constructor
  · rintro ⟨_,g,p,h,_,b⟩
    exact ⟨Nat.le_trans (width s p h) g,height s p h m b⟩
  rintro ⟨g,b⟩
  exact ⟨_,g,panel s,separates s,fun _ _ => unique s,(exact_height s m).mpr b⟩

def pad (s : Ready r d j) (u : Fin k) : List (Letter r) :=
  if h : u.val < count r d 0 j - 1 then panel s ⟨u.val,h⟩ else []

theorem pad_ok (s : Ready r d j) (b : count r d 0 j - 1 ≤ k) :
    Separates s (pad (k:=k) s) := by
  intro i a h
  apply separates s i a
  intro u
  have g := h ⟨u.val,Nat.lt_of_lt_of_le u.isLt b⟩
  unfold pad at g
  rw [dif_pos u.isLt] at g
  exact g

theorem exact_budget (s : Ready r d j) (k m : Nat) :
    (∃ p : Fin k → List (Letter r), Separates s p ∧ (∀ u, (p u).length ≤ m)) ↔
    count r d 0 j - 1 ≤ k ∧ SuffixHorizon.length r d ≤ m := by
  constructor
  · rintro ⟨p,h,b⟩
    exact ⟨width s p h,height s p h m b⟩
  rintro ⟨g,b⟩
  refine ⟨pad s,pad_ok s g,?_⟩
  intro u
  unfold pad
  split
  · exact (exact_height s m).mpr b _
  exact Nat.zero_le _

#print axioms width
#print axioms distinct_budget
#print axioms pad
#print axioms pad_ok
#print axioms exact_budget
end FreeProofAction.SuffixPanel
