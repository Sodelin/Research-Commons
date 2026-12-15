import SpikeCutoffTightDepth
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


def shortCount {G : Nat} (t : Tree G) (a n H : Nat) : Nat :=
  sumFrom (fun k=>if t.cost k<H then 1 else 0) a n

def DepthBand {G : Nat} (t : Tree G) (a n H : Nat) : Prop :=
  ∀ k, a≤k → k<a+n → H≤t.cost k+1 ∧ t.cost k≤H

private theorem arrange (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b (c+d),←Nat.add_assoc b c d,Nat.add_comm b c,
    Nat.add_assoc c b d,←Nat.add_assoc a c (b+d)]

private theorem cancel {a b c : Nat} (h : a+c=b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

private theorem pay (H f : Nat) (lo : H≤f+1) (hi : f≤H) :
    f+(if f<H then 1 else 0)=H := by
  by_cases h : f<H
  · rw [if_pos h]
    exact Nat.le_antisymm h lo
  · rw [if_neg h]
    exact Nat.le_antisymm hi (Nat.le_of_not_lt h)

theorem spent_short {G : Nat} (t : Tree G) (a n H : Nat) (band : DepthBand t a n H) :
    spent t a n+shortCount t a n H=H*n := by
  induction n generalizing a with
  | zero => exact (Nat.mul_zero _).symm
  | succ n ih =>
    have e : a+1+n=a+(n+1) := by rw [Nat.add_right_comm a 1 n]; rfl
    have z := band a (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
    have w := ih (a+1) (fun k l r=>band k (Nat.le_trans (Nat.le_succ _) l) (e ▸ r))
    change (t.cost a+spent t (a+1) n)+((if t.cost a<H then 1 else 0)+shortCount t (a+1) n H)=H*(n+1)
    rw [arrange,pay H (t.cost a) z.1 z.2,w,Nat.mul_succ,Nat.add_comm]

theorem tight_iff_profile {G : Nat} (t : Tree G) (a n H : Nat) (h : CorrectN t a n) :
    ((H+1)*n=spent t a n+(capacity H+1)) ↔
    DepthBand t a n H ∧ shortCount t a n H+n=capacity H+1 := by
  constructor
  · intro tight
    have band : DepthBand t a n H:=tight_depth t a n H h tight
    refine ⟨band,?_⟩
    apply cancel (c:=spent t a n)
    rw [Nat.add_comm _ (spent t a n),Nat.add_comm (capacity H+1) (spent t a n),
      ←Nat.add_assoc,spent_short t a n H band,←Nat.succ_mul,tight]
  · intro z
    rw [←z.2,←Nat.add_assoc,spent_short t a n H z.1,Nat.succ_mul]

theorem minimum_iff_profile {G : Nat} (t : Tree G) (a d : Nat) (h : CorrectN t a (d+1)) :
    (spent t a (d+1)≤spent (synth (leastHeight d) a d) a (d+1)) ↔
    DepthBand t a (d+1) (leastHeight d) ∧
      shortCount t a (d+1) (leastHeight d)+(d+1)=capacity (leastHeight d)+1 := by
  let H := leastHeight d
  let n := d+1
  let best := synth H a d
  have s := attain_budget H a d (least_has_floor d) (enough d)
  have e : spent best a n+(capacity H+1)=(H+1)*n := by
    rw [←s,←Nat.add_assoc,paired_sum,Nat.succ_mul]
  constructor
  · intro op
    apply (tight_iff_profile t a n H h).1
    rw [e.symm,Nat.le_antisymm op (global_least_uniform a d t h)]
  · intro prof
    have tl := (tight_iff_profile t a n H h).2 prof
    rw [e.symm] at tl
    exact Nat.le_of_eq (cancel tl.symm)

#print axioms spent_short
#print axioms tight_iff_profile
#print axioms minimum_iff_profile
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
