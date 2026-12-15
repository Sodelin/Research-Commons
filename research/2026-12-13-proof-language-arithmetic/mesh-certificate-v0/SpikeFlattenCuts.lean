import SpikeOuterCap
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point)
open RateGate (Ready)
variable {A M B : Point} {F : Data}

def CutChain.splice {i : Nat} (l : CutChain A M i) :
    {B : Point} → {j : Nat} → CutChain M B j → CutChain A B (i+j+1)
  | _, _, .leaf z => .push l z
  | _, _, .push r z => .push (l.splice r) z

theorem splice_sound {i j : Nat} (l : CutChain A M i) (r : CutChain M B j)
    (w : Ready (ordinary F A B)) :
    CutHost.Same (variation (l.splice r).tree w) (variation (.join l.tree r.tree) w) := by
  induction r with
  | leaf _ => exact identity _
  | @push B Z j r h ih =>
    let s := first_part w (l.splice r).tree (.leaf h)
    exact via (plus_congr (ih s) (identity _)) (plus_assoc _ _ _)

def cutCount {A B : Point} : Division A B → Nat
  | .leaf _ => 0
  | .join l r => cutCount l + cutCount r + 1

def flatten {A B : Point} (d : Division A B) : CutChain A B (cutCount d) :=
  match d with
  | .leaf h => .leaf h
  | .join l r => (flatten l).splice (flatten r)

theorem flatten_sound (d : Division A B) (w : Ready (ordinary F A B)) :
    CutHost.Same (variation (flatten d).tree w) (variation d w) := by
  induction d with
  | leaf _ => exact identity _
  | join l r ih hg =>
    exact via (splice_sound (flatten l) (flatten r) w)
      (plus_congr (ih (first_part w l r)) (hg (last_part w l r)))

#print axioms CutChain.splice
#print axioms splice_sound
#print axioms flatten
#print axioms flatten_sound
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
