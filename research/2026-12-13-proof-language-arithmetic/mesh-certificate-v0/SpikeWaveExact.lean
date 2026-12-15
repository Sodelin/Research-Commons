import SpikeDyadicWave
import SpikeConstantExact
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
def magnitude (n : Nat) := add (val n) (neg (val (n+1)))
def signedCost (n : Nat) := area (val (n+1)) (val n) (diff n)
def absCost (n : Nat) := area (val (n+1)) (val n) (magnitude n)

theorem swap_gap (A B : Point) : reflect (A ⊞ reflect B) ≡ₚ (B ⊞ reflect A) := by
  have h := via (plus_congr (back (double_reverse B)) (identity _))
    (rev_add (commute A (reflect B)))
  have j := rev_add (back (via (commute _ _) h))
  exact back (via (commute _ _) (rev_add (back (via (commute _ _) j))))

theorem fixedAbs (n : Nat) (T Z : Point) (t : Tagged (site (n+1)) T (site n))
    (u : image absolute wave T Z) : Z ≡ₚ rat (magnitude n) := by
  obtain ⟨A,g,h⟩ := u
  rw [exact_level t g] at h
  refine via h (via ?_ (rational_gap (val n) (val (n+1))))
  have d := (positive_gap.mpr (dyadic_decrease n))
  unfold level high low
  cases even n
  · have e := swap_gap (site (n+1)) (site n)
    have b := (e _).1.mpr d
    change (site (n+1) ⊞ reflect (site n)).U (atom 0) at b
    exact via (negative_side (fun l => (site (n+1) ⊞ reflect (site n)).core.apart _ l b)) e
  exact positive_side (fun r => (site n ⊞ reflect (site (n+1))).core.apart _ d r)

theorem signed_shell (n : Nat) : integral (one_shell n) ≡ₚ rat (signedCost n) :=
  rational_constant_exact _ (fixed n)

theorem abs_shell (n : Nat) : integral (abs_ready (one_shell n)) ≡ₚ rat (absCost n) :=
  rational_constant_exact _ (fixedAbs n)

theorem ratPlus (p q : Value) : rat p ⊞ rat q ≡ₚ rat (add p q) := by
  have h : rat q ≡ₚ reflect (rat (neg q)) := by
    apply CutHost.tight
    · rintro ⟨z,u,l⟩
      have g := Directed.reverse_order (show lt (neg q) (neg z) from l)
      rw [involution,involution] at g
      exact noLt (weak g) u
    rintro ⟨z,u,l⟩
    have g := Directed.reverse_order (show lt (neg z) (neg q) from u)
    rw [involution,involution] at g
    exact noLt (weak g) l
  have e := rational_gap p (neg q)
  rw [involution] at e
  exact via (plus_congr (identity _) h) e

/-- k counts extra shells after the first shell at index n. -/
def bill (cost : Nat → Value) (n : Nat) : Nat → Value
  | 0 => cost n
  | k+1 => add (cost (n+k+1)) (bill cost n k)

theorem blockOrder (n k : Nat) : less (site (n+k+1)) (site n) := by
  induction k with
  | zero => exact dyadic_decrease _
  | succ k ih => exact CutHost.trans (dyadic_decrease _) ih

theorem blockReady (n k : Nat) : Ready (ordinary wave (site (n+k+1)) (site n)) :=
  slice whole (CutHost.asymm (dyadic_positive _)) (anti (Nat.zero_le n)) (blockOrder n k)

theorem exactBlock {cost : Nat → Value}
    (s : ∀ n, Ready (ordinary F (site (n+1)) (site n)))
    (e : ∀ n, integral (s n) ≡ₚ rat (cost n)) (n : Nat)
    (w : ∀ k, Ready (ordinary F (site (n+k+1)) (site n))) (k : Nat) :
    integral (w k) ≡ₚ rat (bill cost n k) := by
  induction k with
  | zero => exact e n
  | succ k ih =>
    exact via (integral_sum (w (k+1)) (s (n+k+1)) (w k))
      (via (plus_congr (e _) ih) (ratPlus _ _))

theorem signed_block (n k : Nat) :
    integral (blockReady n k) ≡ₚ rat (bill signedCost n k) :=
  exactBlock one_shell signed_shell n (blockReady n) k

theorem abs_block (n k : Nat) :
    integral (abs_ready (blockReady n k)) ≡ₚ rat (bill absCost n k) :=
  exactBlock (fun i => abs_ready (one_shell i)) abs_shell n (fun i => abs_ready (blockReady n i)) k

#print axioms swap_gap
#print axioms fixedAbs
#print axioms signed_shell
#print axioms abs_shell
#print axioms ratPlus
#print axioms blockOrder
#print axioms blockReady
#print axioms exactBlock
#print axioms signed_block
#print axioms abs_block
end Stairs
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin
