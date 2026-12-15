import SpikeLadderBuffer
import SpikeCropSensitivity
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
def belowTip : Value := ⟨13,25,by decide⟩
def aboveTip : Value := ⟨53,100,by decide⟩
def regret : Value := ⟨1,200,by decide⟩
def ub : Value := ⟨3,200,by decide⟩
def lb : Value := ⟨1,80,by decide⟩
def halfError : Value := ⟨1,400,by decide⟩
def below : Low := ⟨rat belowTip, CutHost.embed.mpr (show 1*25 < (13:Int)*2 by decide),
  CutHost.asymm (CutHost.embed.mpr (show 13*5 < (3:Int)*25 by decide))⟩
def above : Low := ⟨rat aboveTip, CutHost.embed.mpr (show 1*100 < (53:Int)*2 by decide),
  CutHost.asymm (CutHost.embed.mpr (show 53*5 < (3:Int)*100 by decide))⟩

theorem below_mass : below.m ≡ₚ rat ⟨1,100,by decide⟩ :=
  via (mass_raw below.inner below.bound) (via (shell_segment_exact 0 (a:=val 1) (b:=belowTip)
    (fun e=>CutHost.asymm e e) below.bound (CutHost.embed.mp below.inner)) (stock_rat rfl))
theorem above_mass : above.m ≡ₚ rat ub :=
  via (mass_raw above.inner above.bound) (via (shell_segment_exact 0 (a:=val 1) (b:=aboveTip)
    (fun e=>CutHost.asymm e e) above.bound (CutHost.embed.mp above.inner)) (stock_rat rfl))

theorem same_bounds (d : Low) (h : d = below ∨ d = above) :
    ¬less (rat ub) d.m ∧ ¬less (d.m ⊞ rat regret) (rat ub) := by
  rcases h with r|r
  · cases r
    refine ⟨CutHost.asymm ((replace_order (back below_mass) (identity _)).mp
      (CutHost.embed.mpr (show 1*200 < (3:Int)*100 by decide))), ?_⟩
    have a := via (plus_congr below_mass (identity (rat regret))) (via (ratPlus _ _) (stock_rat (q:=ub) rfl))
    exact fun g=>CutHost.asymm g ((replace_order a (back a)).mp g)
  cases r
  refine ⟨fun g=>CutHost.asymm g ((replace_order (back above_mass) above_mass).mp g),?_⟩
  exact CutHost.asymm ((replace_order (identity _) (plus_congr (back above_mass) (identity _))).mp
    ((replace_order (plus_zero _) (identity _)).mp (strict_right (rat ub)
      (show less origin (rat regret) from CutHost.embed.mpr (show 0*200 < (1:Int)*1 by decide)))))

private theorem switch0 : threshold 0 ≡ₚ rat ⟨21,40,by decide⟩ := switch_tip

private theorem left_gap :
    variation (below.keep 0) below.full ⊞ rat regret ≡ₚ variation (below.skip 0) below.full := by
  have t : below.tip ⊞ rat regret ≡ₚ threshold 0 :=
    via (ratPlus belowTip regret) (via (stock_rat (q:=⟨21,40,by decide⟩) rfl) (back switch0))
  apply cancel_head (C:=below.tip)
  exact via (plus_assoc _ _ _) (via (plus_congr (identity _) (via (commute _ _) t)) (below.gap_balance 0))

private theorem right_gap :
    variation (above.skip 0) above.full ⊞ rat regret ≡ₚ variation (above.keep 0) above.full := by
  have t : threshold 0 ⊞ rat regret ≡ₚ above.tip :=
    via (plus_congr switch0 (identity _)) (via (ratPlus _ _) (stock_rat rfl))
  apply cancel_head (C:=threshold 0)
  exact via (plus_assoc _ _ _) (via (plus_congr (identity _) (via (commute _ _) t)) (back (above.gap_balance 0)))

theorem legacy_tight :
    PeakLadder.Segment.upperLowerBit lb lb = true ∧
    (¬less (rat lb) below.m ∧ ¬less (below.m ⊞ rat halfError) (rat lb)) ∧
    (variation (below.keep 0) below.full ⊞ (rat halfError ⊞ rat halfError)) ≡ₚ
      variation (below.skip 0) below.full := by
  refine ⟨rfl,⟨CutHost.asymm ((replace_order (back below_mass) (identity _)).mp
    (CutHost.embed.mpr (show 1*80 < (1:Int)*100 by decide))),?_⟩,?_⟩
  · have r := via (plus_congr below_mass (identity (rat halfError))) (via (ratPlus _ _) (stock_rat (q:=lb) rfl))
    exact fun g=>CutHost.asymm g ((replace_order r (back r)).mp g)
  exact via (plus_congr (identity _) (via (ratPlus halfError halfError) (stock_rat (q:=regret) rfl))) left_gap

def take (c : Low) : Bool → Division origin c.tip
  | true => c.keep 0
  | false => c.skip 0

/-- Honest information lower bound: one shared transcript forces the rule to
choose the same bit, but one of its two admissible worlds incurs 1/200. -/
theorem indistinguishable (b : Bool) :
    ∃ c : Low, (c = below ∨ c = above) ∧
      ∃ d : Division origin c.tip, cutCount d = 1 ∧
        (variation (take c b) c.full ⊞ rat regret) ≡ₚ variation d c.full := by
  cases b with
  | true => exact ⟨below,.inl rfl,below.skip 0,below.skip_count 0,left_gap⟩
  | false => exact ⟨above,.inr rfl,above.keep 0,above.keep_count 0,right_gap⟩

#print axioms same_bounds
#print axioms legacy_tight
#print axioms indistinguishable
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
