import SpikeWaveSeamSplit
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open MovingWindow (atom)
open GaugeLedger (unit)
open SignedOrderCore PairArithmetic
open CutAudit (lt)

private theorem all_radius_no_less {A B : Point}
    (h : ∀ k, ∀ p : 0<k, Radius A B (unit p)) : ¬less A B := by
  rintro ⟨p,pu,pl⟩
  obtain ⟨q,a,l⟩ := B.core.left p pl
  obtain ⟨r,b,c⟩ := (rat q).core.left p a
  let k := p.d*r.d
  let hk : 0<k := mulPos p.pos r.pos
  exact noLt (transV (single_corner (reverse_radius (h k hk)) l pu)
    (allowance b hk (refl _))) c

theorem all_radius_same {A B : Point}
    (h : ∀ k, ∀ p : 0<k, Radius A B (unit p)) : CutHost.Same A B :=
  CutHost.tight (all_radius_no_less h) (all_radius_no_less (fun k p=>reverse_radius (h k p)))

theorem seam_not_small (n : Nat) : ¬Spike.Stack.Small wave (atom 0) (val 0) (site (n+1)) := by
  intro h
  apply seam_distinct n
  apply all_radius_same
  intro k hk
  obtain ⟨_,a,b⟩ := h k hk
  obtain ⟨l,r⟩ := seam_forces_both n a
  exact b _ _ l r

theorem seam_no_limit (n : Nat) (Z : Point) :
    ¬LimitAt wave (atom 0) (val 0) (site (n+1)) Z :=
  fun e => seam_not_small n (small_of_limit e)

#print axioms all_radius_same
#print axioms seam_not_small
#print axioms seam_no_limit
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
