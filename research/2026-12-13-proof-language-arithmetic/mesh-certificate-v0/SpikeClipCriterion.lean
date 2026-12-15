import SpikePeakGraft
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point less)
open RateGate (Ready)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
variable (L : PeakLadder) {T : Point}
variable (h : less (L.site 1) T) (b : ¬less (L.site 0) T)

def retained := slice (L.one_shell 0) (fun e=>CutHost.asymm e e) b h
def shorter := L.wavePrefix (CutHost.trans (L.pos 1) h) b

theorem retained_opposition :
    Opposed (integral (L.prefixReady 1)) (integral (L.retained h b)) := by
  let A := integral (L.prefixReady 1)
  let B := integral (L.prefixReady 0)
  let C := integral (L.one_shell 0)
  have s : less (absolute B) (absolute C) :=
    (replace_order (via (zero_plus _) (back (L.prefix_norm 0))) (back (L.shell_norm_sum 0))).mp
      (raise_left (L.positive_reading 1) (fun e=>CutHost.asymm e e))
  have p : less origin (absolute A) :=
    (replace_order (identity _) (back (L.prefix_norm 1))).mp (L.positive_reading 1)
  have g : less (absolute B) (score2 A C) :=
    CutHost.trans s ((replace_order (zero_plus _) (identity _)).mp
      (raise_left p (fun e=>CutHost.asymm e e)))
  have f := L.full_shell_sign 0 (L.one_shell 0) (fun e=>CutHost.asymm e e) (fun e=>CutHost.asymm e e)
  have t := L.full_shell_sign 0 (L.retained h b) (fun e=>CutHost.asymm e e) b
  have m := integral_sum (L.prefixReady 0) (L.prefixReady 1) (L.one_shell 0)
  cases z : L.polarity 0 with
  | true =>
    exact .inl ⟨fun a=>peak_opposite g m (fun _ c=>c (f.1 z)) (fun _ u=>u a),CutHost.asymm (t.1 z)⟩
  | false =>
    exact .inr ⟨fun a=>peak_opposite g m (fun u _=>u a) (fun c _=>c (f.2 z)),CutHost.asymm (t.2 z)⟩

theorem clip_threshold :
    less (L.bonus 1) (absolute (integral (L.retained h b))) ↔
    less (L.reading 1) (absolute (integral (L.shorter h b))) ∧
    (absolute (integral (L.retained h b)) ≡ₚ
      (L.reading 1 ⊞ absolute (integral (L.shorter h b)))) :=
  recovery (integral_sum (L.shorter h b) (L.prefixReady 1) (L.retained h b))
    (L.prefix_norm 1) (L.positive_reading 1) (L.retained_opposition h b)

def crop (m : less (L.bonus 1) (absolute (integral (L.retained h b)))) : PeakLadder :=
  L.clip h b _ ((L.clip_threshold h b).mp m).1 (identity _) ((L.clip_threshold h b).mp m).2

#print axioms retained_opposition
#print axioms clip_threshold
#print axioms crop
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
