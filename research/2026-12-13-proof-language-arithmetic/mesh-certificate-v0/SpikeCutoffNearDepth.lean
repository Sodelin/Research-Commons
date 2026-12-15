import SpikeCutoffFullDepth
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

theorem split_odd (n : Nat) : splitHalf (n+n+1)=(n,n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (n+1)+(n+1)+1=(n+n+1)+2 := by
      rw [Nat.succ_add]
      rfl
    rw [e]
    change ((splitHalf (n+n+1)).1+1,(splitHalf (n+n+1)).2+1)=(n+1,n+1+1)
    rw [ih]

def near (H : Nat) := capacity H+capacity H

theorem near_depth (H a : Nat) :
    let t := synth (H+1) a (near H)
    t.cost a=H ∧ ∀ k,a<k → k≤a+near H → t.cost k=H+1 := by
  induction H generalizing a with
  | zero =>
    exact ⟨rfl,fun k h b=>False.elim (Nat.not_lt_of_ge b h)⟩
  | succ H ih =>
    let e := near H
    let p := a+e
    have vh : capacity (H+1)=e+1 := rfl
    have ev : near (H+1)=e+e+1+1 := by
      unfold near
      rw [vh,Nat.succ_add]
      rfl
    have tree :
      synth (H+1+1) a (near (H+1)) =
        .ask p (synth (H+1) a e) (synth (H+1) (p+1) (e+1)) := by
      rw [ev,synth,split_odd]
    have endpoint : (p+1)+(e+1)=a+near (H+1) := by
      change a+e+1+(e+1)=a+near (H+1)
      rw [ev,Nat.succ_add]
      exact congrArg (fun n=>n+1+1) (Nat.add_assoc a e e)
    rw [tree]
    have m := ih a
    have full : Correct (synth (H+1) (p+1) (e+1)) (p+1) (capacity (H+1)) :=
      Eq.mpr (congrArg (Correct (synth (H+1) (p+1) (e+1)) (p+1)) vh)
        (synth_correct (H+1) (p+1) (e+1) (Nat.le_of_eq vh.symm))
    constructor
    · change (if a≤p then (synth (H+1) a e).cost a+1
        else (synth (H+1) (p+1) (e+1)).cost a+1)=H+1
      rw [if_pos (Nat.le_add_right a e)]
      exact congrArg Nat.succ m.1
    intro k al up
    change (if k≤p then (synth (H+1) a e).cost k+1
        else (synth (H+1) (p+1) (e+1)).cost k+1)=H+1+1
    by_cases g : k≤p
    · rw [if_pos g]
      exact congrArg Nat.succ (m.2 k al g)
    rw [if_neg g]
    have high : k≤p+1+capacity (H+1) :=
      Nat.le_trans up (Nat.le_of_eq (endpoint.symm.trans (congrArg (Nat.add (p+1)) vh.symm)))
    have z := full_depth (synth (H+1) (p+1) (e+1)) (p+1) k full (Nat.lt_of_not_ge g) high
    exact congrArg Nat.succ z

-- Exterior padding disproves the corresponding unqualified statement.
def paddedSingleton : Tree 1 := .ask 0 (.halt 0) (.halt 0)

theorem padded_correct : Correct paddedSingleton 0 0 := by
  intro k _ h
  have e := Nat.eq_zero_of_le_zero h
  rw [e]
  rfl

theorem padded_cost : paddedSingleton.cost 0=1 := rfl

#print axioms split_odd
#print axioms near_depth
#print axioms padded_correct
#print axioms padded_cost
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
