import SpikeDyadicSites
import SpikeChanges
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
open CutHost (Point less)
open RateGate (Ready)

def ShellSigns (F : Data) : Prop :=
  ∀ n : Nat,
  (∃ r : Ready (ordinary F (dyadicSite (n+n+1)) (dyadicSite (n+n))),
    less origin (integral r)) ∧
  (∃ r : Ready (ordinary F (dyadicSite (n+n+2)) (dyadicSite (n+n+1))),
    less (integral r) origin)

theorem shell_changes {F : Data} {T : Point} (s : ShellSigns F) (g : less origin T) :
    Changes F origin T := by
  obtain ⟨n,ul,lr,rs,st⟩ := dyadic_both T g
  exact ⟨⟨_,_,CutHost.asymm (CutHost.trans ul lr),CutHost.asymm st,(s n).1⟩,
    ⟨_,_,CutHost.asymm ul,CutHost.asymm (CutHost.trans rs st),(s n).2⟩⟩

theorem shell_nonattainment {F : Data} {T : Point} (s : ShellSigns F)
    (d : Division origin T) (w : Ready (ordinary F origin T)) :
    less (variation d w) (integral (abs_ready w)) :=
  persistent d w (fun _ g _ => shell_changes s g)

#print axioms shell_changes
#print axioms shell_nonattainment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
