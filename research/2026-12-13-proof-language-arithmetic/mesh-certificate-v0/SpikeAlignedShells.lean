import SpikeDefectSplice
import SpikeNormalizedMass
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
open OrientedCut (neg involution)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open CutAudit (lt)

theorem reflect_rational (a : Value) : CutHost.Same (reflect (rat a)) (rat (neg a)) := by
  intro p
  change (lt a (neg p) ↔ lt p (neg a)) ∧ (lt (neg p) a ↔ lt (neg a) p)
  constructor <;> constructor <;> intro h <;>
    have t := Directed.reverse_order h <;> rwa [involution] at t

theorem shell_attains (n : Nat) :
    CutHost.Same (absolute (integral (one_shell n))) (integral (abs_ready (one_shell n))) := by
  have h := via (signed_shell n) (signedCost_normal n)
  have t := normalized_abs_shell n
  cases e : even n
  · have p : (integral (one_shell n)).U (atom 0) := by
      apply (h _).2.mpr
      change lt (stockValue (polarity n) n) (atom 0)
      unfold polarity
      rw [e]
      change (-1:Int)*1 < 0*scale4 (n+1)
      rw [timesComm (-1) 1,Int.one_mul,zeroTimes]
      decide
    have a := negative_side (fun l => (integral (one_shell n)).core.apart _ l p)
    have b : neg (stockValue (polarity n) n) = unitMass n := by
      unfold polarity
      rw [e]
      rfl
    exact via a (via (reflected h) (via (reflect_rational _) (by rw [b]; exact back t)))
  · have p : (integral (one_shell n)).L (atom 0) := by
      apply (h _).1.mpr
      change lt (atom 0) (stockValue (polarity n) n)
      unfold polarity
      rw [e]
      change 0*scale4 (n+1) < (1:Int)*1
      rw [zeroTimes,Int.one_mul]
      exact positive 0
    have a := positive_side (fun u => (integral (one_shell n)).core.apart _ p u)
    have b : stockValue (polarity n) n = unitMass n := by
      unfold polarity
      rw [e]
      rfl
    exact via a (via h (by rw [b]; exact back t))

def alignedFrom (n : Nat) : Nat → Division origin (site n)
  | 0 => .leaf (dyadic_positive n)
  | k+1 => .join (alignedFrom (n+1) k) (.leaf (dyadic_decrease n))

def prefixReady (n : Nat) : Ready (ordinary wave origin (site n)) :=
  slice whole (fun z=>CutHost.asymm z z) (anti (Nat.zero_le n)) (dyadic_positive _)

theorem aligned_reduces (n k : Nat) (D : Point)
    (h : CutHost.Same (integral (abs_ready (prefixReady (n+k))))
      (plusPoint (absolute (integral (prefixReady (n+k)))) D)) :
    CutHost.Same (integral (abs_ready (prefixReady n)))
      (plusPoint (variation (alignedFrom n k) (prefixReady n)) D) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    have g : n+(k+1) = (n+1)+k := by
      rw [Nat.succ_add,Nat.add_succ]
    rw [g] at h
    exact defect_splice (alignedFrom (n+1) k) (.leaf (dyadic_decrease n)) (prefixReady n)
      (ih _ h) (back (shell_attains n))

#print axioms reflect_rational
#print axioms shell_attains
#print axioms aligned_reduces
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
