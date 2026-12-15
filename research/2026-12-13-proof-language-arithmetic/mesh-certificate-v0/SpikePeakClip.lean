import SpikePeakGain
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace PeakLadder
variable (L : PeakLadder) {T : Point}

def reset (p : Point) (f : Nat → Point) : Nat → Point
  | 0 => p
  | n+1 => f (n+1)

/-- Replace the outer boundary inside the first shell. Only the new
    prefix norm and its separation and local mass need recertification. -/
def clip (h : less (L.site 1) T) (b : ¬less (L.site 0) T)
    (P : Point) (p : less (L.reading 1) P)
    (outer : absolute (integral (L.wavePrefix (CutHost.trans (L.pos 1) h) b)) ≡ₚ P)
    (shell : absolute (integral (slice (L.one_shell 0) (fun e=>CutHost.asymm e e) b h)) ≡ₚ
      (L.reading 1 ⊞ P)) : PeakLadder where
  wave := L.wave
  site := reset T L.site
  pos := fun n => by
    cases n with
    | zero => exact CutHost.trans (L.pos 1) h
    | succ m => exact L.pos (m+1)
  down := fun n => by
    cases n with
    | zero => exact h
    | succ m => exact L.down (m+1)
  cofinal := fun X a => by
    obtain ⟨n,g⟩ := L.cofinal X a
    exact ⟨n+1,CutHost.trans (L.down n) g⟩
  prefixReady := fun n => by
    cases n with
    | zero => exact L.wavePrefix (CutHost.trans (L.pos 1) h) b
    | succ m => exact L.prefixReady (m+1)
  one_shell := fun n => by
    cases n with
    | zero => exact slice (L.one_shell 0) (fun e=>CutHost.asymm e e) b h
    | succ m => exact L.one_shell (m+1)
  reading := reset P L.reading
  prefix_norm := fun n => by
    cases n with
    | zero => exact outer
    | succ m => exact L.prefix_norm (m+1)
  smaller := fun n => by
    cases n with
    | zero => exact p
    | succ m => exact L.smaller (m+1)
  shell_norm_sum := fun n => by
    cases n with
    | zero => exact shell
    | succ m => exact L.shell_norm_sum (m+1)
  polarity := L.polarity
  full_shell_sign := fun n _ _ w l r => by
    cases n with
    | zero => exact L.full_shell_sign 0 w l (fun z => (CutHost.cotrans z T).elim b r)
    | succ m => exact L.full_shell_sign (m+1) w l r
end PeakLadder

namespace ClippedWave
def tip : Value := ⟨4,5,positive 4⟩
def tenth : Value := ⟨1,10,positive 9⟩
def cost : Value := ⟨3,20,positive 19⟩
theorem h : less (site 1) (rat tip) := CutHost.embed.mpr (show 1*5 < (4:Int)*2 by decide)
theorem b : ¬ less (site 0) (rat tip) :=
  CutHost.asymm (CutHost.embed.mpr (show 4*1 < (1:Int)*5 by decide))
def short : Ready (ordinary wave (site 1) (rat tip)) :=
  slice (one_shell 0) (fun e=>CutHost.asymm e e) b h
def start : Ready (ordinary wave origin (rat tip)) :=
  wavePrefix (CutHost.trans (dyadic_positive 1) h) b

theorem short_exact : integral short ≡ₚ rat cost :=
  via (shell_segment_exact 0 (a:=val 1) (b:=tip) (fun e=>CutHost.asymm e e) b
    (CutHost.embed.mp h)) (stock_rat rfl)

theorem start_exact : integral start ≡ₚ rat tenth :=
  via (integral_sum start (signedTailReady 0) short)
    (via (plus_congr (signed_remainder 0) short_exact) (via (ratPlus _ _) (stock_rat rfl)))

theorem norm_of_pos {X P : Point} (a : X ≡ₚ P) (g : less origin P) : absolute X ≡ₚ P :=
  via (split_positive (CutHost.asymm ((replace_order (identity _) (back a)).mp g))).2.2 a

def ladder : PeakLadder :=
  waveLadder.clip h b (rat tenth)
    (CutHost.embed.mpr (show 1*10 < (1:Int)*20 by decide))
    (norm_of_pos start_exact (CutHost.embed.mpr (show 0*10 < (1:Int)*1 by decide)))
    (via (norm_of_pos short_exact (CutHost.embed.mpr (show 0*20 < (3:Int)*1 by decide)))
      (back (via (ratPlus (geometricNorm 1) tenth) (stock_rat rfl))))

theorem unequal_ratios :
    ladder.reading 0 ≡ₚ (ladder.reading 1 ⊞ ladder.reading 1) ∧
    less (ladder.reading 2 ⊞ ladder.reading 2) (ladder.reading 1) := by
  constructor
  · exact back (via (ratPlus (geometricNorm 1) (geometricNorm 1)) (stock_rat rfl))
  · apply (replace_order (ratPlus (geometricNorm 2) (geometricNorm 2)) (identity _)).mpr
    exact CutHost.embed.mpr (show 160*20 < (1:Int)*6400 by decide)

#print axioms PeakLadder.clip
#print axioms short_exact
#print axioms start_exact
#print axioms ladder
#print axioms unequal_ratios
end ClippedWave
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
