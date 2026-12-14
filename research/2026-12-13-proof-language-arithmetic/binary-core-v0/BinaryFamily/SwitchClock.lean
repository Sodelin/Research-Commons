import BinaryFamily.UnsignedClock

namespace SwitchClock
open BareClockDistinction

def swap (s : Bool × Bool) : Bool × Bool := (s.2,s.1)
def flipSecond (s : Bool × Bool) : Bool × Bool := (s.1,!s.2)
def tick (s : Bool × Bool) : Bool × Bool := flipSecond (swap s)
def undo (s : Bool × Bool) : Bool × Bool := swap (flipSecond s)
def seed : Bool × Bool := (false,false)

theorem passes_exact :
    twice tick seed = (true,true) ∧
    thrice tick seed = (true,false) ∧ fiveTimes tick seed = (false,true) :=
  ⟨rfl,rfl,rfl⟩

theorem distinguishes : Distinguishes tick seed := by
  unfold Distinguishes
  decide

theorem one_switch_insufficient (f : Bool → Bool) (z : Bool) :
    ¬ Distinguishes f z := by
  unfold Distinguishes
  cases twice f z <;> cases thrice f z <;> cases fiveTimes f z <;> decide

theorem undoTick (s : Bool × Bool) : undo (tick s)=s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem tickUndo (s : Bool × Bool) : tick (undo s)=s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem twice_flips_both (s : Bool × Bool) : twice tick s=(!s.1,!s.2) := by
  cases s
  rfl

theorem four_ticks_return (s : Bool × Bool) : tick (thrice tick s)=s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rfl

#print axioms passes_exact
#print axioms one_switch_insufficient
#print axioms undoTick
#print axioms tickUndo
#print axioms twice_flips_both
#print axioms four_ticks_return
end SwitchClock
