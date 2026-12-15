import SpikeLadderBracketCheck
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











structure IntervalReceipt (c : Segment L) (a b : Nat) where
  lo : Flag c a
  hi : Flag c b
  nonwin : lo.bit = false
  win : hi.bit = true

namespace IntervalReceipt
variable {c : Segment L} {a b : Nat} (r : c.IntervalReceipt a b)

include r

theorem high_wins : c.Wins b := r.hi.sound.mp r.win

theorem through_low {k : Nat} (h : k≤a) : ¬c.Wins k :=
  fun w=>Bool.noConfusion (r.nonwin.symm.trans (r.lo.sound.mpr (c.strict_persists h w)))

theorem beyond_high {k : Nat} (h : b≤k) : c.Wins k :=
  c.strict_persists h r.high_wins

theorem bounds_order : a < b :=
  Nat.lt_of_not_ge (fun h=>r.through_low h r.high_wins)

theorem exact_if_adjacent (e : b=a+1) : c.First b := by
  have t : c.Wins (a+1) := e ▸ r.high_wins
  have v : c.First (a+1) := (c.first_succ a).mpr ⟨t,r.through_low (Nat.le_refl a)⟩
  exact e.symm ▸ v

def adjudicateAdjacent (e : b=a+1) : {k : Nat // k=b ∧ c.First k} :=
  ⟨b,rfl,r.exact_if_adjacent e⟩

omit r in
private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

def find (f : Nat → Bool) (test : c.Check f) : {k : Nat // a<k ∧ k≤b ∧ c.First k} :=
  let d := b-(a+1)
  have e : (a+1)+d=b := width_exact r.bounds_order
  let k := c.finish f test (a+1) d (e.symm ▸ r.high_wins)
    (fun j l=>r.through_low (Nat.le_of_lt_succ l))
  ⟨k.val,k.property.1,e ▸ k.property.2.1,k.property.2.2⟩

theorem no_unknown_before {k : Nat} (q : k<a) : less (c.K k) (c.S k) :=
  c.strict_skip k ((CutHost.cotrans (reading_decreases L q) c.m).resolve_left
    (r.through_low (Nat.le_refl _)))

#print axioms bounds_order
#print axioms adjudicateAdjacent
#print axioms find
#print axioms no_unknown_before
end IntervalReceipt
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
