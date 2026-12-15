import SpikeCropClass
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



open SignedOrderCore PairArithmetic

private theorem swap (X Y Z : Point) : ((X ⊞ Y) ⊞ Z) ≡ₚ ((X ⊞ Z) ⊞ Y) :=
  via (plus_assoc _ _ _) (via (plus_congr (identity X) (commute Y Z)) (back (plus_assoc _ _ _)))

theorem gap_balance (k : Nat) :
    (variation (c.keep k) c.full ⊞ threshold k) ≡ₚ
    (variation (c.skip k) c.full ⊞ c.tip) := by
  let U := c.m ⊞ c.m
  let V := waveLadder.bonus (k+2)
  let X := variation (c.keep k) c.full
  let Y := variation (c.skip k) c.full
  have p : (X ⊞ V) ≡ₚ (Y ⊞ U) := by
    apply cancel_head (C:=c.m)
    exact via (swap X V c.m) (via (plus_congr (c.keep_paid k) (identity V))
      (via (swap U (pay k) V) (via (plus_congr (commute U V) (identity _))
        (via (swap V U (pay k)) (via (plus_congr (back (c.skip_paid k)) (identity U))
          (swap Y c.m U))))))
  exact via (back (plus_assoc X V (site 1))) (via (plus_congr p (identity _))
    (via (plus_assoc Y U (site 1)) (plus_congr (identity _) (tip_all c.inner c.bound))))

theorem gap_exact (k : Nat) :
    (reflect (variation (c.skip k) c.full) ⊞ variation (c.keep k) c.full) ≡ₚ
      (reflect (threshold k) ⊞ c.tip) := by
  have h := rev_add (c.gap_balance k)
  exact rev_add (via (back h) (via (back (plus_assoc _ _ _)) (commute _ _))) |> back

theorem threshold_strict {i j : Nat} (h : i < j) : less (threshold j) (threshold i) :=
  tip_order.mpr (seam_norm_strict (Nat.add_lt_add_right h 2))

theorem threshold_left (k : Nat) : less (site 1) (threshold k) := by
  have h := waveLadder.positive_reading (k+2)
  exact (replace_order (zero_plus _) (identity _)).mp
    (raise_left ((replace_order (zero_plus _) (identity _)).mp
      (raise_left h (CutHost.asymm h))) (fun z=>CutHost.asymm z z))

theorem threshold_right (k : Nat) : less (threshold k) (rat crossover) :=
  (replace_order (identity _) Crop.at_cross).mp
    (tip_order.mpr (seam_norm_strict (Nat.succ_lt_succ (Nat.zero_lt_succ k))))

def atSwitch (k : Nat) : Low :=
  ⟨threshold k,threshold_left k,CutHost.asymm (threshold_right k)⟩

theorem unique_switch {i j : Nat}
    (l : variation (c.keep i) c.full ≡ₚ variation (c.skip i) c.full)
    (r : variation (c.keep j) c.full ≡ₚ variation (c.skip j) c.full) : i=j := by
  have e := via (back ((c.tie_at i).mp l)) ((c.tie_at j).mp r)
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun h=>CutHost.asymm (threshold_strict h)
    ((replace_order e (back e)).mp (threshold_strict h))))
    (Nat.le_of_not_lt (fun h=>CutHost.asymm (threshold_strict h)
    ((replace_order (back e) e).mp (threshold_strict h))))

theorem eventual_keep : ∃ n, ∀ k, n ≤ k → less (threshold k) c.tip := by
  have g := (full_shell_sign 0 (waveLadder.retained c.inner c.bound)
    (fun e=>CutHost.asymm e e) c.bound).1 rfl
  have p := (replace_order (identity _) (back (mass_raw c.inner c.bound))).mp g
  obtain ⟨n,h⟩ := dyadic_cofinal c.m p
  have m : ¬less (site n) (rat (geometricNorm n)) := by
    intro e
    have d := CutHost.embed.mp e
    change (1:Int)*(5*scale4 n) < 1*dyadicDen n at d
    rw [Int.one_mul,Int.one_mul] at d
    have z : 0<dyadicDen n := (val n).pos
    have s := scale z (show (1:Int) ≤ dyadicDen n from z)
    rw [timesComm (dyadicDen n) 1,Int.one_mul,←scale_square] at s
    have t := rightScale (positiveScale4 n) (show (1:Int)≤5 by decide)
    rw [Int.one_mul] at t
    exact noLt (tri s t) d
  refine ⟨n,?_⟩
  intro k a
  have u := (CutHost.cotrans h _).resolve_left m
  have r := CutHost.trans (seam_norm_strict (Nat.lt_of_le_of_lt a (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))) u
  exact (replace_order (identity _) (tip_all c.inner c.bound)).mp (tip_order.mpr r)

theorem eventually_unique : ∃ n, ∀ k, n ≤ k → ∀ d : Division origin c.tip, cutCount d = k+1 →
    (c.Best k (variation d c.full) ↔ Positioned 0 (flatten d)) := by
  obtain ⟨n,h⟩ := c.eventual_keep
  refine ⟨n,?_⟩
  intro k a d r
  have g := h k a
  exact (c.classify d k r).trans ⟨fun b=> (b.resolve_right (fun z=>z.2 g)).1,
    fun p=>.inl ⟨p,CutHost.asymm g⟩⟩

#print axioms gap_balance
#print axioms gap_exact
#print axioms threshold_strict
#print axioms atSwitch
#print axioms unique_switch
#print axioms eventual_keep
#print axioms eventually_unique
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
