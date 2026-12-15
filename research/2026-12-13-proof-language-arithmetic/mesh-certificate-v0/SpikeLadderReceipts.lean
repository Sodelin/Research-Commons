import SpikeLadderFirstBudget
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







structure Flag (c : Segment L) (k : Nat) where
  bit : Bool
  sound : bit = true ↔ c.Wins k

def Inputs (c : Segment L) : Nat → Type
  | 0 => Flag c 0
  | k+1 => Flag c k × Flag c (k+1)

def reads (c : Segment L) (k : Nat) : Inputs c k → Bool :=
  match k with
  | 0 => fun current => current.bit
  | _+1 => fun (prior,current) => (!prior.bit) && current.bit

private theorem rejected {k : Nat} (q : Flag c k) : (!q.bit) = true ↔ ¬c.Wins k :=
  ⟨fun h w=>Bool.noConfusion ((congrArg Bool.not (q.sound.mpr w)).symm.trans h),
    fun g=>by
      have aux (b : Bool) (e : q.bit = b) : (!b) = true := by
        cases b with
        | false => rfl
        | true => exact False.elim (g (q.sound.mp e))
      exact aux _ rfl⟩

private theorem both (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b
  · exact ⟨fun g=>Bool.noConfusion g,fun g=>g.1⟩
  · exact ⟨fun g=>Bool.noConfusion g,fun g=>g.1⟩
  · exact ⟨fun g=>Bool.noConfusion g,fun g=>g.2⟩
  · exact ⟨fun _=>⟨rfl,rfl⟩,fun _=>rfl⟩

theorem reads_exact (k : Nat) (a : Inputs c k) : reads c k a = true ↔ c.First k := by
  cases k with
  | zero => exact a.sound.trans c.first_zero.symm
  | succ k =>
    exact (both _ _).trans ⟨fun h=>(c.first_succ k).mpr ⟨a.2.sound.mp h.2,(c.rejected a.1).mp h.1⟩,
      fun h=>⟨(c.rejected a.1).mpr ((c.first_succ k).mp h).2,a.2.sound.mpr ((c.first_succ k).mp h).1⟩⟩

def validate (k : Nat) (a : Inputs c k) : Option {j : Nat // c.First j} :=
  if h : reads c k a = true then some ⟨k,(c.reads_exact k a).mp h⟩ else none

#print axioms reads_exact
#print axioms validate
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
