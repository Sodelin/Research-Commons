import SpikeCropMinimax
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same


namespace Low
open SignedOrderCore PairArithmetic


private theorem chain {A B C : Point} (a : ¬less A B) (b : ¬less B C) : ¬less A C :=
  fun g=>(CutHost.cotrans g B).elim a b

theorem minimax (B : Box) (k : Nat) (choose : Bool) :
    (∀ b E, (∀ c, InBox B c → c.Safe k (c.price k b ⊞ E)) → ¬less E origin →
      ¬less E (risk B k choose)) ↔ ¬less (risk B k (!choose)) (risk B k choose) := by
  constructor
  · intro h
    exact h _ _ (risk_attains B k _) (risk_nonnegative B k _)
  intro h b E s n
  have t := risk_minimal B k b E n s
  cases choose <;> cases b
  · exact t
  · exact chain t h
  · exact chain t h
  · exact t

theorem keep_dominates (B : Box) (k : Nat)
    (a : ¬less B.lo.tip (threshold k)) :
    ∀ c, InBox B c → c.Safe k (c.price k true) := by
  intro c h d n
  exact c.keep_optimal k (chain h.1 a) d n

theorem skip_dominates (B : Box) (k : Nat)
    (a : ¬less (threshold k) B.hi.tip) :
    ∀ c, InBox B c → c.Safe k (c.price k false) := by
  intro c h d n
  exact c.skip_optimal k (chain a h.2) d n

#print axioms minimax
#print axioms keep_dominates
#print axioms skip_dominates
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
