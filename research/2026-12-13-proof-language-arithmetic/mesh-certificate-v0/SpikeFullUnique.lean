import SpikePositionsSuffice
import SpikePureWindowSigns
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open CircleCover (reflect)
open OrientedCut (neg involution)

theorem flip_less {A B : Point} (h : less A B) : less (reflect B) (reflect A) := by
  obtain ⟨p,u,l⟩ := h
  refine ⟨neg p,?_,?_⟩
  · change B.L (neg (neg p))
    rw [involution]
    exact l
  change A.U (neg (neg p))
  rw [involution]
  exact u

theorem strict_complete : StrictCap := by
  intro n T a b no
  let w := wavePrefix a (CutHost.asymm b)
  let C := rat (geometricNorm n)
  have g := seam_norm_strict (Nat.lt_succ_self n)
  have z := (replace_order (back (prefix_norm (n+1))) (identity _)).mp g
  have l : less (site (n+1)) T → False := by
    intro t
    let u := slice (one_shell n) (fun e=>CutHost.asymm e e) (CutHost.asymm b) t
    let v := slice (one_shell n) (CutHost.asymm t) (fun e=>CutHost.asymm e e) b
    have i := integral_sum w (prefixReady (n+1)) u
    have j := integral_sum (prefixReady n) w v
    have k := full_shell_sign n u (fun e=>CutHost.asymm e e) (CutHost.asymm b)
    have m := full_shell_sign n v (CutHost.asymm t) (fun e=>CutHost.asymm e e)
    have p : ¬less C (integral (prefixReady n)) :=
      abs_major (fun e=>CutHost.asymm e e) ∘ (replace_order (back (prefix_norm n)) (identity _)).mp
    have q : ¬less C (reflect (integral (prefixReady n))) :=
      abs_minor (fun e=>CutHost.asymm e e) ∘ (replace_order (back (prefix_norm n)) (identity _)).mp
    apply no
    apply absolute_gap.mpr
    cases e : even n
    · have d := (replace_order (back i) (plus_zero _)).mp
        (strict_pair_right (fun c=>CutHost.asymm c c) (k.2 e))
      have f := (replace_order (back j) (plus_zero _)).mp
        (strict_pair_right (fun c=>CutHost.asymm c c) (m.2 e))
      exact ⟨positive_gap.mpr (CutHost.trans d ((CutHost.cotrans z _).resolve_left (above _ _))),
        positive_sum.mpr ((CutHost.cotrans (flip_less f) _).resolve_right q)⟩
    have d := (replace_order (plus_zero _) (back i)).mp
      (strict_pair_right (fun c=>CutHost.asymm c c) (k.1 e))
    have f := (replace_order (plus_zero _) (back j)).mp
      (strict_pair_right (fun c=>CutHost.asymm c c) (m.1 e))
    exact ⟨positive_gap.mpr ((CutHost.cotrans f _).resolve_right p),
      positive_sum.mpr (CutHost.trans (flip_less d) ((CutHost.cotrans z _).resolve_left
        (abs_minor (fun c=>CutHost.asymm c c))))⟩
  exact no ((CutHost.cotrans g _).resolve_left (primitive_prefix (n+1) a l))

theorem global_unique (n : Nat) (d : Division origin (site n)) :
    CutHost.Same (variation d (prefixReady n))
      (variation (alignedFrom n (cutCount d)) (prefixReady n)) ↔ Positioned n (flatten d) :=
  position_criterion strict_complete n d

#print axioms strict_complete
#print axioms global_unique
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
