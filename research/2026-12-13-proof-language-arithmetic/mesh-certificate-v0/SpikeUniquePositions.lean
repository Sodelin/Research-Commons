import SpikeLateLoss
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
variable {T : Point}

/-- Every internal cut agrees semantically with the corresponding seam.
    This ignores tree bracketing and the choice of real representation. -/
def Positioned (n : Nat) {T : Point} {k : Nat} : CutChain origin T k → Prop
  | .leaf _ => True
  | @CutChain.push _ _ M _ d _ => CutHost.Same M (site (n+1)) ∧ Positioned (n+1) d

def StrictCap := ∀ (n : Nat) {T : Point} (a : less origin T) (b : less T (site n)),
  ¬¬less (absolute (integral (wavePrefix a (CutHost.asymm b)))) (rat (geometricNorm n))

theorem positions_forced (cap : StrictCap) (n : Nat) {k : Nat} (d : CutChain origin T k)
    (b : ¬less (site n) T) (w : Ready (ordinary wave origin T))
    (best : ¬less (variation d.tree w) (variation (alignedFrom n k) (prefixReady n))) :
    Positioned n d := by
  induction d generalizing n with
  | leaf h => exact True.intro
  | @push T M k e q ih =>
    have lo := late_loss n e q b w best
    let u := first_part w e.tree (.leaf q)
    let v := last_part w e.tree (.leaf q)
    have x := primitive_prefix n (CutHost.trans e.tree.ordered q) b
    have t := edge_norm (integral_sum w u v)
    have l := arbitrary_chain k (n+1) e lo u (Nat.le_refl _)
    have y : ¬less (absolute (integral v)) (absolute (integral (one_shell n))) :=
      fun h => best (strict_pair_right l h)
    have z := shell_norm_sum n
    have hi : ¬less M (site (n+1)) := by
      intro early
      apply cap (n+1) e.tree.ordered early
      intro p
      have g := (replace_order (identity _) (back z)).mp (raise_left p x)
      exact y ((CutHost.cotrans g _).resolve_left t)
    have s := grow_sum (primitive_prefix (n+1) e.tree.ordered lo) x
    have bound : ¬less (absolute (integral (one_shell n))) (absolute (integral v)) :=
      fun a => (CutHost.cotrans ((replace_order z (identity _)).mp a) _).elim s t
    exact ⟨CutHost.tight hi lo, ih (n+1) lo u (fun a => best (raise_left a bound))⟩

theorem division_forced (cap : StrictCap) (n : Nat) (d : Division origin (site n))
    (best : ¬less (variation d (prefixReady n))
      (variation (alignedFrom n (cutCount d)) (prefixReady n))) :
    Positioned n (flatten d) :=
  positions_forced cap n (flatten d) (fun z => CutHost.asymm z z) (prefixReady n)
    (fun z => best ((replace_order (flatten_sound _ _) (identity _)).mp z))

#print axioms Positioned
#print axioms positions_forced
#print axioms division_forced
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
