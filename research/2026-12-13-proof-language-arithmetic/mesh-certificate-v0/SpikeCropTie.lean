import SpikeCropThreshold
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

def tipPoint := rat boundary
theorem inside : less (site 1) tipPoint :=
  CutHost.embed.mpr (show 1*10 < (7:Int)*2 by decide)
theorem bound : ¬less (site 0) tipPoint :=
  CutHost.asymm (CutHost.embed.mpr (show 7*1 < (1:Int)*10 by decide))
def prefixTie := waveLadder.shorter inside bound
def outerTie := waveLadder.retained inside bound

theorem tie_value : integral outerTie ≡ₚ rat tenth :=
  via (shell_segment_exact 0 (a:=val 1) (b:=boundary) (fun e=>CutHost.asymm e e)
    bound (CutHost.embed.mp inside)) (stock_rat rfl)

theorem tie_signed : integral prefixTie ≡ₚ rat (geometricNorm 1) :=
  via (integral_sum prefixTie (prefixReady 1) outerTie)
    (via (plus_congr (signed_remainder 0) tie_value) (via (ratPlus _ _) (stock_rat rfl)))

theorem tie_abs : absolute (integral prefixTie) ≡ₚ rat (geometricNorm 1) :=
  norm_of_pos tie_signed (CutHost.embed.mpr (show 0*20 < (1:Int)*1 by decide))

theorem tie_edge : absolute (integral outerTie) ≡ₚ
    (rat (geometricNorm 1) ⊞ absolute (integral prefixTie)) :=
  via (via (mass_raw inside bound) tie_value)
    (back (via (plus_congr (identity _) tie_abs) (via (ratPlus _ _) (stock_rat rfl))))

def canon : Nat → Division origin tipPoint
  | 0 => .leaf (CutHost.trans (dyadic_positive 1) inside)
  | k+1 => .join (alignedFrom 1 k) (.leaf inside)

def price (k : Nat) := variation (canon k) prefixTie

theorem better (k : Nat) : less (price k) (price (k+1)) := by
  cases k with
  | zero =>
    have p := (replace_order (identity _) (back (prefix_norm 1))).mp
      (waveLadder.positive_reading 1)
    have t := (replace_order (zero_plus _) (back tie_edge)).mp
      (raise_left (waveLadder.positive_reading 1) (fun e=>CutHost.asymm e e))
    exact (replace_order (zero_plus _) (identity _)).mp (raise_left p (CutHost.asymm t))
  | succ k => exact raise_left (aligned_more 1 k) (fun e=>CutHost.asymm e e)

theorem tie_chain (k : Nat) {j : Nat} (d : CutChain origin tipPoint j) (m : j ≤ k) :
    ¬less (price k) (variation d.tree prefixTie) := by
  cases d with
  | leaf a => exact variation_lower (canon k) prefixTie
  | @push _ M j e y =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ m)
    | succ k =>
      have p := pure_sub (one_shell 0) outerTie (fun e=>CutHost.asymm e e) bound (shell_pure 0)
      refine cap_outer prefixTie (dyadic_positive 1) inside outerTie p k ?_ e y
        (Nat.le_of_succ_le_succ m)
      intro Y i u x g l
      let a := first_part prefixTie u.tree (.leaf x)
      let v := last_part prefixTie u.tree (.leaf x)
      have t := edge_norm (integral_sum prefixTie a v)
      have s := grow_sum (primitive_prefix 1 u.tree.ordered l)
        (show ¬less (absolute (integral prefixTie)) (absolute (integral prefixTie)) from
          fun e=>CutHost.asymm e e)
      have w : ¬less (absolute (integral outerTie)) (absolute (integral v)) :=
        fun z => (CutHost.cotrans ((replace_order tie_edge (identity _)).mp z) _).elim s t
      exact grow_sum (arbitrary_chain k 1 u l a g) w

theorem tie_optimum (k : Nat) (d : Division origin tipPoint) (m : cutCount d ≤ k) :
    ¬less (price k) (variation d prefixTie) :=
  fun z => tie_chain k (flatten d) m
    ((replace_order (identity _) (back (flatten_sound d prefixTie))).mp z)

#print axioms tie_signed
#print axioms tie_abs
#print axioms tie_edge
#print axioms better
#print axioms tie_optimum
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
