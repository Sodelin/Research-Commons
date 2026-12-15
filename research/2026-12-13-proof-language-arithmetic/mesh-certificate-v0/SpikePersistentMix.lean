import SpikeAttain
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
open CutHost (Point less)
open RateGate (Ready)

variable {F : Data} {X Y : Point}

-- A local obstruction tied to the left endpoint does not depend on how
-- the rest of the partition is constructed or how it is parenthesized.
def PrefixMixed (F : Data) (X Y : Point) : Prop :=
  ∀ {Z : Point}, less X Z → ¬less Y Z →
    ∀ w : Ready (ordinary F X Z), Mixed w

theorem prefix_witness (d : Division X Y) (w : Ready (ordinary F X Y))
    (h : PrefixMixed F X Y) : Witness d w := by
  induction d with
  | leaf o => exact h o (fun z => CutHost.asymm z z) w
  | join l r ih _ =>
    apply Or.inl
    apply ih (first_part w l r)
    intro Z xz yz
    apply h xz
    intro e
    exact yz (CutHost.trans r.ordered e)

theorem prefix_nonattainment (d : Division X Y) (w : Ready (ordinary F X Y))
    (h : PrefixMixed F X Y) :
    less (variation d w) (integral (abs_ready w)) :=
  (strict_loss d w).mpr (prefix_witness d w h)

#print axioms prefix_witness
#print axioms prefix_nonattainment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
