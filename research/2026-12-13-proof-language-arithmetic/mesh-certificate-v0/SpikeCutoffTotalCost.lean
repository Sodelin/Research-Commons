import SpikeCutoffSavings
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

private theorem le_cancel {a b c : Nat} (h : a+c≤b+c) : a≤b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem cost_le {H : Nat} (t : Tree H) (k : Nat) : t.cost k≤H := by
  induction t with
  | halt => exact Nat.zero_le _
  | @ask H p yes no iy ineg =>
    change (if k≤p then yes.cost k+1 else no.cost k+1)≤H+1
    by_cases g : k≤p
    · rw [if_pos g]; exact Nat.succ_le_succ iy
    rw [if_neg g]; exact Nat.succ_le_succ ineg

def spent {H : Nat} (t : Tree H) (a n : Nat) := sumFrom t.cost a n

theorem paired_sum {H : Nat} (t : Tree H) (a n : Nat) :
    spent t a n+saved t a n=H*n := by
  induction n generalizing a with
  | zero => exact (Nat.mul_zero _).symm
  | succ n ih =>
    change (t.cost a+spent t (a+1) n)+((H-t.cost a)+saved t (a+1) n)=H*(n+1)
    rw [Nat.add_assoc (t.cost a),←Nat.add_assoc (spent t (a+1) n),
      Nat.add_comm (spent t (a+1) n) (H-t.cost a),
      Nat.add_assoc (H-t.cost a) (spent t (a+1) n),
      ←Nat.add_assoc (t.cost a),width (cost_le t a),ih,Nat.mul_succ,Nat.add_comm]

private theorem zero_sum (a n : Nat) : sumFrom (fun _=>0) a n=0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact (Nat.zero_add _).trans (ih (a+1))

private theorem self_sub (H : Nat) : H-H=0 := by
  induction H with
  | zero => rfl
  | succ H ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

private theorem next_sub (H : Nat) : H+1-H=1 := by
  induction H with
  | zero => rfl
  | succ H ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

theorem near_saved (H a : Nat) :
    saved (synth (H+1) a (near H)) a (near H+1)=1 := by
  let t := synth (H+1) a (near H)
  have d := near_depth H a
  change ((H+1)-t.cost a)+sumFrom (fun k=>(H+1)-t.cost k) (a+1) (near H)=1
  rw [d.1,next_sub]
  have v := sum_agree (f:=fun k=>(H+1)-t.cost k) (g:=fun _=>0) (a+1) (near H)
    (fun k b c=>by
      have m : a+1+near H=a+near H+1 := Nat.add_right_comm _ _ _
      have z := d.2 k b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le c (Nat.le_of_eq m)))
      change (H+1)-t.cost k=0
      rw [z,self_sub])
  rw [v,zero_sum]

theorem near_total_optimal (H a : Nat) (t : Tree (H+1)) (h : CorrectN t a (near H+1)) :
    spent (synth (H+1) a (near H)) a (near H+1) ≤ spent t a (near H+1) := by
  let n := near H+1
  let best := synth (H+1) a (near H)
  have z : saved t a n≤1 := by
    apply le_cancel (c:=n)
    have q := saved_budget t a n h
    change saved t a n+n≤n+1 at q
    exact Nat.le_trans q (Nat.le_of_eq (Nat.add_comm n 1))
  apply le_cancel (c:=1)
  have b := paired_sum best a n
  rw [near_saved] at b
  exact Nat.le_trans (Nat.le_of_eq (b.trans (paired_sum t a n).symm)) (Nat.add_le_add_left z _)

theorem near_exact_total (H a : Nat) :
    spent (synth (H+1) a (near H)) a (near H+1)+1=(H+1)*(near H+1) := by
  have h := paired_sum (synth (H+1) a (near H)) a (near H+1)
  rw [near_saved] at h
  exact h

#print axioms paired_sum
#print axioms near_saved
#print axioms near_total_optimal
#print axioms near_exact_total
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
