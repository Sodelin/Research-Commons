import SpikeCluster
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
variable {F : Data} {A B X Y Z P S : Point}

inductive CutChain (A : Point) : Point → Nat → Type where
  | leaf {B : Point} (h : less A B) : CutChain A B 0
  | push {B M : Point} {k : Nat} (d : CutChain A M k) (h : less M B) : CutChain A B (k+1)

def CutChain.tree {B : Point} {k : Nat} : CutChain A B k → Division A B
  | .leaf h => .leaf h
  | .push d h => .join d.tree (.leaf h)

/-- On a terminal region of one sign, to upper-bound every finite cut chain
    it suffices to consider last cuts at or earlier than the region's start.
    A cut strictly beyond that start can be slid back, or removed when the
    preceding cut is already in that region. -/
theorem cap_outer (w : Ready (ordinary F A B)) (a : less A S) (b : less S B)
    (s : Ready (ordinary F S B)) (p : ¬Mixed s) (k : Nat)
    (h : ∀ {M : Point} {j : Nat}, (d : CutChain A M j) → (q : less M B) → j≤k →
      ¬less S M → ¬less P (variation (.join d.tree (.leaf q)) w))
    {j : Nat} (d : CutChain A Y j) (q : less Y B) (m : j≤k) :
    ¬less P (variation (.join d.tree (.leaf q)) w) := by
  induction d with
  | @leaf Y u =>
    intro win
    apply h (.leaf u) q m _ win
    intro x
    have t := (CutHost.cotrans win (variation (cutAt a b) w)).resolve_left
      (h (.leaf a) b m (fun e => CutHost.asymm e e))
    exact peak_right_end w s a x q t p
  | @push Y Z j d z ih =>
    intro win
    apply h (.push d z) q m _ win
    intro x
    have i : ¬less Z S := by
      intro r
      have t := cluster_slide w d.tree r x q s p
      exact (CutHost.cotrans win _).elim
        (h (.push d r) b m (fun e => CutHost.asymm e e)) t
    let v := last_part w d.tree (cutAt z q)
    have f := pure_sub s v i (fun e => CutHost.asymm e e) p
    have g := cluster_merge w d.tree z q f
    exact ih (CutHost.trans z q) (Nat.le_trans (Nat.le_succ j) m)
      ((replace_order (identity _) g).mp win)

#print axioms CutChain.tree
#print axioms cap_outer
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
