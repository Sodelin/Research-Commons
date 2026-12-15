import SpikeCutoffWeightedBellman
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)

open SignedOrderCore PairArithmetic

namespace CutoffInformation

namespace QueryLower


def wChoice {T : Type} (score : T→Nat) (o : Nat→T) : Nat→T
  | 0 => o 0
  | d+1 => let b := wChoice score o d; if score (o (d+1))<score b then o (d+1) else b

theorem wChoice_valid {T : Type} (score : T→Nat) (o : Nat→T) (d : Nat)
    (P : T→Prop) (all : ∀ i, i≤d → P (o i)) : P (wChoice score o d) := by
  induction d with
  | zero => exact all 0 (Nat.le_refl _)
  | succ d ih =>
    change P (if score (o (d+1))<score (wChoice score o d) then o (d+1) else wChoice score o d)
    by_cases b : score (o (d+1))<score (wChoice score o d)
    · rw [if_pos b]; exact all (d+1) (Nat.le_refl _)
    · rw [if_neg b]; exact ih (fun i p=>all i (Nat.le_trans p (Nat.le_succ _)))

theorem wChoice_best {T : Type} (score : T→Nat) (o : Nat→T) (d i : Nat)
    (hi : i≤d) : score (wChoice score o d)≤score (o i) := by
  induction d with
  | zero =>
    cases Nat.eq_zero_of_le_zero hi
    exact Nat.le_refl _
  | succ d ih =>
    have prev : score (wChoice score o (d+1))≤score (wChoice score o d) := by
      change score (if score (o (d+1))<score (wChoice score o d) then o (d+1) else wChoice score o d)≤score (wChoice score o d)
      by_cases h : score (o (d+1))<score (wChoice score o d)
      · rw [if_pos h]; exact Nat.le_of_lt h
      · rw [if_neg h]; exact Nat.le_refl _
    by_cases e : i=d+1
    · rw [e]
      change score (if score (o (d+1))<score (wChoice score o d) then o (d+1) else wChoice score o d)≤score (o (d+1))
      by_cases h : score (o (d+1))<score (wChoice score o d)
      · rw [if_pos h]; exact Nat.le_refl _
      · rw [if_neg h]; exact Nat.le_of_not_lt h
    · exact Nat.le_trans prev (ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi e)))

def wsynth (w : Nat→Nat) : (G : Nat)→Nat→Nat→Tree G
  | 0, a, _ => .halt a
  | _+1, a, 0 => .halt a
  | _+1, a, 1 => .halt a
  | G+1, a, d+2 => wChoice (fun t=>weighted w t a (d+2))
      (fun i=>Tree.ask (a+i) (wsynth w G a (i+1)) (wsynth w G (a+i+1) (d-i+1))) d

private theorem width {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

private theorem split_count {i d : Nat} (h : i≤d) : (i+1)+(d-i+1)=d+2 := by
  rw [Nat.add_succ,Nat.add_right_comm i 1 (d-i),width h]

private theorem oneCorrect {G : Nat} (a n : Nat) (h : n≤1) : CorrectN (Tree.halt (H:=G) a) a n := by
  intro k l r
  exact (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le r (Nat.add_le_add_left h _))) l).symm

private theorem ask_correct {G : Nat} {p a l r : Nat} {yes no : Tree G}
    (mid : a+l=p+1) (hy : CorrectN yes a l) (hn : CorrectN no (p+1) r) :
    CorrectN (Tree.ask p yes no) a (l+r) := by
  intro k lo hi
  have he : (p+1)+r=a+(l+r) := (congrArg (fun b=>b+r) mid.symm).trans (Nat.add_assoc _ _ _)
  change (if k≤p then yes.out k else no.out k)=k
  by_cases b : k≤p
  · rw [if_pos b]
    exact hy k lo (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le b) (Nat.le_of_eq mid.symm))
  · rw [if_neg b]
    exact hn k (Nat.lt_of_not_ge b) (he.symm ▸ hi)

theorem wsynth_correct (w : Nat→Nat) (G a n : Nat) (enough : n≤G+1) :
    CorrectN (wsynth w G a n) a n := by
  induction G generalizing a n with
  | zero => exact oneCorrect a n enough
  | succ G ih =>
    cases n with
    | zero => exact oneCorrect a 0 (Nat.zero_le _)
    | succ n =>
      cases n with
      | zero => exact oneCorrect a 1 (Nat.le_refl 1)
      | succ d =>
        have m := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ enough)
        unfold wsynth
        apply wChoice_valid (P:=fun t=>CorrectN t a (d+2))
        intro i hi
        have e := split_count hi
        rw [←e]
        exact ask_correct (Nat.add_succ a i)
          (ih a (i+1) (Nat.succ_le_succ (Nat.le_trans hi m)))
          (ih (a+i+1) (d-i+1) (Nat.succ_le_succ (Nat.le_trans (Nat.sub_le _ _) m)))

#print axioms wChoice_best
#print axioms wsynth_correct
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
