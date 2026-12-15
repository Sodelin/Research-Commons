import SpikeCutoffWeightedSynthesis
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

private theorem width {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

private theorem split_count {i d : Nat} (h : i≤d) : (i+1)+(d-i+1)=d+2 := by
  rw [Nat.add_succ,Nat.add_right_comm i 1 (d-i),width h]


private theorem halt_zero (w : Nat→Nat) {G : Nat} (p a n : Nat) :
    weighted w (Tree.halt (H:=G) p) a n=0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change w a*0+weighted w (Tree.halt (H:=G) p) (a+1) n=0
    rw [Nat.mul_zero,Nat.zero_add,ih]

private theorem tiny_zero (w : Nat→Nat) (G a n : Nat) (small : n≤1) :
    weighted w (wsynth w G a n) a n=0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have z := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ small)
    cases z
    cases G with
    | zero => exact halt_zero w a a 1
    | succ G => exact halt_zero w a a 1

theorem wsynth_optimal (w : Nat→Nat) {G : Nat} (t : Tree G) (F a n : Nat)
    (enough : n≤F+1) (h : CorrectN t a n) :
    weighted w (wsynth w F a n) a n≤weighted w t a n := by
  induction t generalizing F a n with
  | @halt G p =>
    have small : n≤1 := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
        cases n with
        | zero => exact Nat.le_refl _
        | succ n =>
          have h₀ := h a (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
          have h₁ := h (a+1) (Nat.le_succ _) (Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_add_right _ _)))
          exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self a) (h₀.symm.trans h₁))
    rw [tiny_zero w F a n small]; exact Nat.zero_le _
  | @ask G p yes no iy ineg =>
    let v := fun a n=>weighted w (wsynth w F a n) a n
    have cy {j : Nat} (lo : a≤j) (hi : j<a+n) (b : j≤p) : yes.out j=j := by
      have w := h j lo hi
      change (if j≤p then yes.out j else no.out j)=j at w
      rw [if_pos b] at w
      exact w
    have cn {j : Nat} (lo : a≤j) (hi : j<a+n) (b : ¬j≤p) : no.out j=j := by
      have w := h j lo hi
      change (if j≤p then yes.out j else no.out j)=j at w
      rw [if_neg b] at w
      exact w
    by_cases l : p<a
    · have g (k : Nat) (lo : a≤k) : ¬k≤p := Nat.not_le_of_lt (Nat.lt_of_lt_of_le l lo)
      rw [weighted_ask,sum_agree (g:=fun k=>w k*no.cost k) a n
        (fun k lo _=>congrArg (fun j=>w k*j) (if_neg (g k lo)))]
      exact Nat.le_trans (ineg F a n enough (fun j lo hi=>cn lo hi (g j lo))) (Nat.le_add_right _ _)
    by_cases r : a+n≤p+1
    · have g (k : Nat) (hi : k<a+n) : k≤p := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi r)
      rw [weighted_ask,sum_agree (g:=fun k=>w k*yes.cost k) a n
        (fun k _ hi=>congrArg (fun j=>w k*j) (if_pos (g k hi)))]
      exact Nat.le_trans (iy F a n enough (fun j lo hi=>cy lo hi (g j hi))) (Nat.le_add_right _ _)

    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      cases n with
      | zero => rw [tiny_zero w F a 1 (Nat.le_refl _)]; exact Nat.zero_le _
      | succ d =>
        cases F with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ enough))
        | succ F =>
          let i := p-a
          have ip : a+i=p := width (Nat.le_of_not_lt l)
          have hi : i≤d := by
            apply Nat.le_of_not_lt
            intro b
            have q := Nat.succ_le_succ (Nat.add_le_add_left b a)
            rw [ip] at q
            exact r q
          let left := i+1
          let right := d-i+1
          have mid : a+left=p+1 := (Nat.add_succ a i).trans (congrArg (fun j=>j+1) ip)
          have whole : left+right=d+2 := split_count hi
          have e : (p+1)+right=a+(d+2) :=
            (congrArg (fun j=>j+right) mid.symm).trans ((Nat.add_assoc _ _ _).trans
              (congrArg (fun j=>a+j) whole))
          have stop : a+left≤a+(d+2) :=
            Nat.le_trans (Nat.le_of_eq mid) (Nat.le_of_lt (Nat.lt_of_not_ge r))
          have y : CorrectN yes a left := fun j lo hi=>cy lo (Nat.lt_of_lt_of_le hi stop)
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi (Nat.le_of_eq mid)))
          have z : CorrectN no (p+1) right := fun j lo hi=>cn
            (Nat.le_trans (Nat.le_of_not_lt l) (Nat.le_trans (Nat.le_succ _) lo))
            (Nat.lt_of_lt_of_le hi (Nat.le_of_eq e)) (Nat.not_le_of_lt lo)
          have m := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ enough)
          have L := iy F a left (Nat.succ_le_succ (Nat.le_trans hi m)) y
          have R := ineg F (p+1) right (Nat.succ_le_succ (Nat.le_trans (Nat.sub_le _ _) m)) z
          let ma := fun i=>Tree.ask (a+i) (wsynth w F a (i+1)) (wsynth w F (a+i+1) (d-i+1))
          have take := wChoice_best (fun t=>weighted w t a (d+2)) ma d i hi
          change weighted w (wsynth w (F+1) a (d+2)) a (d+2)≤
            weighted w (ma i) a (d+2) at take
          apply Nat.le_trans take
          have q : ma i=Tree.ask p (wsynth w F a left) (wsynth w F (p+1) right) := by
            unfold ma left right
            rw [ip]
          rw [q,←whole,weighted_split w p _ _ a left right mid,weighted_split w p _ _ a left right mid]
          exact Nat.add_le_add_right (Nat.add_le_add L R) _

#print axioms wsynth_optimal
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
