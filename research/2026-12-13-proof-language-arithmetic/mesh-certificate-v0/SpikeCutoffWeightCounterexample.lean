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


private def weights : Nat→Nat
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | _ => 3

private def middle : Tree 2 :=
  .ask 1 (.ask 0 (.halt 0) (.halt 1)) (.ask 2 (.halt 2) (.halt 3))

private def outside : Tree 3 :=
  .ask 0 (.halt 0) (.ask 2 (.ask 1 (.halt 1) (.halt 2)) (.halt 3))

private theorem four_correct {G : Nat} (t : Tree G) (h₀ : t.out 0=0) (h₁ : t.out 1=1)
    (h₂ : t.out 2=2) (h₃ : t.out 3=3) : CorrectN t 0 4 := by
  intro k _ hi
  cases k with
  | zero => exact h₀
  | succ k =>
    cases k with
    | zero => exact h₁
    | succ k =>
      cases k with
      | zero => exact h₂
      | succ k =>
        cases k with
        | zero => exact h₃
        | succ k =>
          exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hi)

theorem nonuniform_balance_counterexample :
    ∃ (w : Nat→Nat) (balanced : Tree 2) (cheaper : Tree 3),
      CorrectN balanced 0 4 ∧ CorrectN cheaper 0 4 ∧
      (mass w 0 2=mass w 2 2) ∧
      mass w 0 1<mass w 1 3 ∧ mass w 3 1<mass w 0 3 ∧
      weighted w balanced 0 4=16 ∧ weighted w cheaper 0 4=15 := by
  refine ⟨weights,middle,outside,four_correct _ rfl rfl rfl rfl,
    four_correct _ rfl rfl rfl rfl,rfl,?_,?_,rfl,rfl⟩
  · exact Nat.le_succ_of_le (Nat.le_refl 4)
  · exact Nat.le_succ_of_le (Nat.le_refl 4)

#print axioms nonuniform_balance_counterexample
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
