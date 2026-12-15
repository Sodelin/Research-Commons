import SpikeCropRiskExec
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



namespace Risk
open EndpointMotion (add)

def clamp (p : Value) : Value := if decide (p.v < 0) then MovingWindow.atom 0 else p

theorem clamp_rational (p : Value) : sup origin (rat p) ≡ₚ rat (clamp p) := by
  let b := decide (p.v < 0)
  have f (z : Bool) (h : b=z) : sup origin (rat p) ≡ₚ rat (if z then MovingWindow.atom 0 else p) := by
    cases z with
    | true =>
      apply greatest
      apply CutHost.asymm
      apply CutHost.embed.mpr
      change p.v*1 < (0:Int)*p.d
      rw [timesComm _ 1,Int.one_mul,zeroTimes]
      exact of_decide_eq_true h
    | false =>
      have g : ¬less (rat p) origin := by
        intro e
        have q := CutHost.embed.mp e
        change p.v*1 < (0:Int)*p.d at q
        rw [timesComm _ 1,Int.one_mul,zeroTimes] at q
        exact Bool.noConfusion (h.symm.trans (decide_eq_true q))
      have c : sup origin (rat p) ≡ₚ sup (rat p) origin := fun _=>⟨Or.comm,And.comm⟩
      exact via c (greatest g)
  exact f b rfl

def cost (k : Nat) (l u : Value) : Bool → Value
  | true => clamp (add (OrientedCut.neg l) (cutoff k))
  | false => clamp (add (OrientedCut.neg (cutoff k)) u)

theorem evaluated_risk (B : Box) (k : Nat) (l u : Value)
    (hl : B.lo.tip ≡ₚ rat l) (hu : B.hi.tip ≡ₚ rat u) (b : Bool) :
    risk B k b ≡ₚ rat (cost k l u b) := by
  have h := exact_costs B k l u hl hu
  cases b with
  | true => exact via h.1 (clamp_rational _)
  | false => exact via h.2 (clamp_rational _)

#print axioms clamp_rational
#print axioms evaluated_risk
end Risk
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
