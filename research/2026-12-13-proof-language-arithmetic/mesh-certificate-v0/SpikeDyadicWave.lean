import SpikeDyadicStairs
import SpikeConstantSigns
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Scatter
variable {hi : 0<i} {hk : 0<k} {p q : Value}


namespace Transform
open OrientedCut (neg involution)
variable {m : Int} {R₀ : Data}


namespace Lattice
open CircleCover (reflect)
variable {f g : Point → Point}


local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Stairs
open Stair

theorem up (n : Nat) : less origin (level (n+n)) := by
  unfold level high low
  rw [(parity n).1]
  exact CutHost.left.mpr (positive_gap.mpr (dyadic_decrease _))

theorem down (n : Nat) : less (level (n+n+1)) origin := by
  have cancel (A : Point) : (A ⊞ reflect A) ≡ₚ origin :=
    via (commute _ _) (rev_add (back (plus_zero A)))
  unfold level high low
  rw [(parity n).2]
  have t := raise_left (B:=reflect (site (n+n+1))) (D:=reflect (site (n+n+1)))
    (dyadic_decrease (n+n+1)) (fun e => CutHost.asymm e e)
  exact (replace_order (identity _) (cancel _)).mp t

theorem one_shell (n : Nat) : Ready (ordinary wave (site (n+1)) (site n)) :=
  slice whole (CutHost.asymm (dyadic_positive _)) (anti (Nat.zero_le n)) (dyadic_decrease n)

theorem rational_gap (p q : Value) :
    (rat p ⊞ reflect (rat q)) ≡ₚ rat (add p (OrientedCut.neg q)) := by
  apply CutHost.tight
  · rintro ⟨z,u,l⟩
    obtain ⟨x,y,g,h,d⟩ := (plus_upper _ _ _).mp u
    have i := Directed.reverse_order (show lt (OrientedCut.neg y) q from h)
    rw [involution] at i
    exact noLt (transV (both (weak (show lt p x from g)) (weak i)) (weak d)) l
  rintro ⟨z,u,l⟩
  obtain ⟨x,y,g,h,d⟩ := (plus_lower _ _ _).mp l
  have i := Directed.reverse_order (show lt q (OrientedCut.neg y) from h)
  rw [involution] at i
  exact noLt (transV (both (weak (show lt x p from g)) (weak i)) (weak u)) d

def diff (n : Nat) := add (val (high n)) (OrientedCut.neg (val (low n)))

theorem fixed (n : Nat) (T Z : Point) (t : Tagged (site (n+1)) T (site n)) (u : wave T Z) :
    Z ≡ₚ rat (diff n) := by
  rw [exact_level t u]
  exact rational_gap _ _

theorem signs : ShellSigns wave := by
  intro n
  constructor
  · refine ⟨one_shell (n+n),positive_constant (one_shell (n+n))
      (CutHost.embed.mp (dyadic_decrease _)) ?_ (fixed _)⟩
    have e := (replace_order (identity origin)
      (rational_gap (val (high (n+n))) (val (low (n+n))))).mp (up n)
    have t := CutHost.embed.mp e
    change (0:Int)*(diff (n+n)).d < (diff (n+n)).v*1 at t
    rw [zeroTimes,timesComm _ 1,Int.one_mul] at t
    exact t
  refine ⟨one_shell (n+n+1),negative_constant (one_shell (n+n+1))
    (CutHost.embed.mp (dyadic_decrease _)) ?_ (fixed _)⟩
  have e := (replace_order (rational_gap (val (high (n+n+1))) (val (low (n+n+1))))
    (identity origin)).mp (down n)
  have t := CutHost.embed.mp e
  change (diff (n+n+1)).v*1 < (0:Int)*(diff (n+n+1)).d at t
  rw [zeroTimes,timesComm _ 1,Int.one_mul] at t
  exact t

-- Every positive prefix of the exhibited field has the precise strict
-- supremum, yet not a single finite division there attains it.
theorem everywhere (h : less origin T) (b : ¬less (site 0) T) :
    ∃ r : Ready (ordinary wave origin T),
      (∀ p, (integral (abs_ready r)).L p ↔ ∃ d : Division origin T, (variation d r).L p) ∧
      (∀ d : Division origin T, less (variation d r) (integral (abs_ready r))) := by
  have r := slice whole (fun z => CutHost.asymm z z) b h
  exact ⟨r,strict_sup r, fun d => shell_nonattainment signs d r⟩

#print axioms up
#print axioms down
#print axioms one_shell
#print axioms rational_gap
#print axioms fixed
#print axioms signs
#print axioms everywhere
end Stairs
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin
