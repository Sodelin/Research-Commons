import SpikeCutoffTotalCost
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

def floorWidth : Nat → Nat
  | 0 => 0
  | H+1 => capacity H

private theorem split_floor (H d : Nat) (h : floorWidth (H+1)≤d+1) :
    floorWidth H≤(splitHalf d).1 ∧ floorWidth H≤(splitHalf d).2 := by
  cases H with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ H =>
    let C := capacity H
    let l := (splitHalf d).1
    let r := (splitHalf d).2
    have low : C+C≤d := Nat.le_of_succ_le_succ h
    have s := split_sum d
    have o := split_order d
    have l₀ : C≤l := by
      apply Nat.le_of_not_lt
      intro t
      have nr : r≤C := Nat.le_trans o.2 t
      exact Nat.not_lt_of_ge low
        (Nat.lt_of_le_of_lt (Nat.le_of_eq s.symm) (Nat.add_lt_add_of_lt_of_le t nr))
    exact ⟨l₀,Nat.le_trans l₀ o.1⟩

private theorem arrange (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b (c+d),←Nat.add_assoc b c d,Nat.add_comm b c,
    Nat.add_assoc c b d,←Nat.add_assoc a c (b+d)]

theorem attain_budget (H a d : Nat) (lo : floorWidth H≤d) (hi : d≤capacity H) :
    saved (synth H a d) a (d+1)+(d+1)=capacity H+1 := by
  induction H generalizing a d with
  | zero =>
    have e := Nat.eq_zero_of_le_zero hi
    cases e
    rfl
  | succ H ih =>
    cases d with
    | zero =>
      cases H with
      | zero => rfl
      | succ H => exact False.elim (Nat.not_succ_le_zero _ lo)
    | succ d =>
      let h := splitHalf d
      let p := a+h.1
      let yes := synth H a h.1
      let no := synth H (p+1) h.2
      let f := fun k => (H+1)-(Tree.ask p yes no).cost k
      let fl := fun k=>H-yes.cost k
      let fr := fun k=>H-no.cost k
      have l := split_floor H d lo
      have r := child_bound (Nat.le_of_succ_le_succ hi)
      have s : h.1+h.2=d := split_sum d
      have eq : h.1+1+(h.2+1)=d+1+1 := by
        rw [Nat.add_succ,Nat.add_right_comm h.1 1 h.2,s]
      have sy (k : Nat) (q : k≤p) : f k=fl k := by
        change (H+1)-(if k≤p then yes.cost k+1 else no.cost k+1)=H-yes.cost k
        rw [if_pos q,Nat.succ_sub_succ_eq_sub]
      have sn (k : Nat) (q : ¬k≤p) : f k=fr k := by
        change (H+1)-(if k≤p then yes.cost k+1 else no.cost k+1)=H-no.cost k
        rw [if_neg q,Nat.succ_sub_succ_eq_sub]
      have hp : a+(h.1+1)=p+1 := rfl
      have L : sumFrom f a (h.1+1)=sumFrom fl a (h.1+1) :=
        sum_agree a _ (fun k _ v=>sy k (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le v (Nat.le_of_eq hp))))
      have R : sumFrom f (p+1) (h.2+1)=sumFrom fr (p+1) (h.2+1) :=
        sum_agree _ _ (fun k u _=>sn k (Nat.not_le_of_lt u))
      change sumFrom f a (d+1+1)+(d+1+1)=capacity (H+1)+1
      rw [←eq,sum_join,hp,L,R,arrange]
      change (saved yes a (h.1+1)+(h.1+1))+
        (saved no (p+1) (h.2+1)+(h.2+1))=capacity (H+1)+1
      rw [ih a h.1 l.1 r.1,ih (p+1) h.2 l.2 r.2,Nat.succ_add]
      rfl

theorem uniform_optimal (H a d : Nat) (lo : floorWidth H≤d) (hi : d≤capacity H)
    (t : Tree H) (h : CorrectN t a (d+1)) :
    spent (synth H a d) a (d+1) ≤ spent t a (d+1) := by
  have s := attain_budget H a d lo hi
  have p := saved_budget t a (d+1) h
  have q : saved t a (d+1)≤saved (synth H a d) a (d+1) := by
    have b := Nat.le_trans p (Nat.le_of_eq s.symm)
    have cancel {a b c : Nat} (h : a+c≤b+c) : a≤b := by
      induction c with
      | zero => exact h
      | succ c ih => exact ih (Nat.le_of_succ_le_succ h)
    exact cancel b
  have e : spent (synth H a d) a (d+1)+saved (synth H a d) a (d+1) =
    spent t a (d+1)+saved t a (d+1) := (paired_sum _ _ _).trans (paired_sum _ _ _).symm
  have r := Nat.le_trans (Nat.add_le_add_left q (spent (synth H a d) a (d+1))) (Nat.le_of_eq e)
  have cancel {a b c : Nat} (h : a+c≤b+c) : a≤b := by
    induction c with
    | zero => exact h
    | succ c ih => exact ih (Nat.le_of_succ_le_succ h)
  exact cancel r

theorem least_has_floor (d : Nat) : floorWidth (leastHeight d)≤d := by
  cases e : leastHeight d with
  | zero => exact Nat.zero_le _
  | succ H =>
    have q : capacity H<d := Nat.lt_of_not_ge (fun h=>
      Nat.not_succ_le_self H (Nat.le_trans (Nat.le_of_eq e.symm) (minimalHeight d H h)))
    exact Nat.le_of_lt q

theorem least_uniform (a d : Nat) (t : Tree (leastHeight d)) (h : CorrectN t a (d+1)) :
    spent (synth (leastHeight d) a d) a (d+1) ≤ spent t a (d+1) :=
  uniform_optimal _ a d (least_has_floor d) (enough d) t h

#print axioms attain_budget
#print axioms uniform_optimal
#print axioms least_uniform
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
