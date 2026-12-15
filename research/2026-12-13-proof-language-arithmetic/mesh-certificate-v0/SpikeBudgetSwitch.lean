import SpikeCropEnvelope
import SpikeBudgetGap
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Low
variable (c : Low)

private theorem peel (n k : Nat) :
    variation (alignedFrom n (k+1)) (prefixReady n) ≡ₚ
      (waveLadder.bonus (n+k+1) ⊞ variation (alignedFrom n k) (prefixReady n)) := by
  induction k generalizing n with
  | zero =>
    exact via (plus_congr (prefix_norm (n+1)) (shell_norm_sum n))
      (via (back (plus_assoc _ _ _)) (plus_congr (identity _) (back (prefix_norm n))))
  | succ k ih =>
    have h := ih (n+1)
    rw [Nat.add_right_comm n 1 k] at h
    exact via (plus_congr h (identity (absolute (integral (one_shell n))))) (plus_assoc _ _ _)

def threshold (k : Nat) := recoverTip (rat (geometricNorm (k+2)))
def pay (k : Nat) := variation (alignedFrom 1 k) (prefixReady 1)

theorem keep_paid (k : Nat) : (variation (c.keep k) c.full ⊞ c.m) ≡ₚ
    ((c.m ⊞ c.m) ⊞ pay k) :=
  via (plus_assoc (pay k) c.m c.m) (commute _ _)

theorem skip_paid (k : Nat) : (variation (c.skip k) c.full ⊞ c.m) ≡ₚ
    (waveLadder.bonus (k+2) ⊞ pay k) := by
  have h := peel 1 k
  rw [Nat.add_comm 1 k] at h
  have u := c.second_edge (last_part c.full (alignedFrom 2 k) (.leaf c.across))
  have g := via (plus_congr u (identity c.m)) (via (plus_assoc B c.z c.m)
    (via (plus_congr (identity B) c.balance) (back (shell_norm_sum 1))))
  exact via (plus_assoc (variation (alignedFrom 2 k) (prefixReady 2)) _ _) (via
    (plus_congr (identity _) g) h)

private theorem shift {X Y U V W R : Point}
    (a : (X ⊞ R) ≡ₚ ((U ⊞ U) ⊞ W)) (b : (Y ⊞ R) ≡ₚ ((V ⊞ V) ⊞ W)) :
    less X Y ↔ less (recoverTip U) (recoverTip V) :=
  ⟨fun h=>raise_left (cancel_strict_right ((replace_order a b).mp
    (raise_left h (fun g=>CutHost.asymm g g)))) (fun g=>CutHost.asymm g g),
   fun h=>cancel_strict_right ((replace_order a b).mpr
    (raise_left (cancel_strict_right h) (fun g=>CutHost.asymm g g)))⟩

theorem early_at (k : Nat) : less (variation (c.keep k) c.full) (variation (c.skip k) c.full)
    ↔ less c.tip (threshold k) :=
  (shift (U:=c.m) (V:=rat (geometricNorm (k+2))) (c.keep_paid k) (c.skip_paid k)).trans
    (replace_order (tip_all c.inner c.bound) (identity _))

theorem late_at (k : Nat) : less (variation (c.skip k) c.full) (variation (c.keep k) c.full)
    ↔ less (threshold k) c.tip :=
  (shift (V:=c.m) (U:=rat (geometricNorm (k+2))) (c.skip_paid k) (c.keep_paid k)).trans
    (replace_order (identity _) (tip_all c.inner c.bound))

theorem skip_optimal (k : Nat) (a : ¬less (threshold k) c.tip)
    (d : Division origin c.tip) (m : cutCount d ≤ k+1) :
    ¬less (variation (c.skip k) c.full) (variation d c.full) :=
  c.envelopes k (fun z=>a ((c.late_at k).mp z)) (fun z=>CutHost.asymm z z) d m

theorem keep_optimal (k : Nat) (a : ¬less c.tip (threshold k))
    (d : Division origin c.tip) (m : cutCount d ≤ k+1) :
    ¬less (variation (c.keep k) c.full) (variation d c.full) :=
  c.envelopes k (fun z=>CutHost.asymm z z) (fun z=>a ((c.early_at k).mp z)) d m

theorem tie_at (k : Nat) : variation (c.keep k) c.full ≡ₚ variation (c.skip k) c.full
    ↔ c.tip ≡ₚ threshold k := by
  constructor
  · intro h
    exact CutHost.tight (fun z=>CutHost.asymm ((c.early_at k).mpr z)
      ((replace_order h (back h)).mp ((c.early_at k).mpr z)))
      (fun z=>CutHost.asymm ((c.late_at k).mpr z)
      ((replace_order (back h) h).mp ((c.late_at k).mpr z)))
  intro h
  exact CutHost.tight (fun z=>CutHost.asymm ((c.early_at k).mp z)
    ((replace_order h (back h)).mp ((c.early_at k).mp z)))
    (fun z=>CutHost.asymm ((c.late_at k).mp z)
    ((replace_order (back h) h).mp ((c.late_at k).mp z)))

#print axioms keep_paid
#print axioms skip_paid
#print axioms early_at
#print axioms late_at
#print axioms skip_optimal
#print axioms keep_optimal
#print axioms tie_at
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
