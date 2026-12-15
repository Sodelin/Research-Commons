import SpikeWaveParts
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
open CutHost (Point)
open RateGate (Ready)
open RealGrid (guess)
open PiecewiseMesh (pair)

local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

private theorem identify_sum (A B : Point) :
    Dom (guess (A ⊞ B)) (pair (guess A) (guess B)) ∧
    Dom (pair (guess A) (guess B)) (guess (A ⊞ B)) := by
  let l := RealGrid.ready (A ⊞ B)
  let r := plus_ready (RealGrid.ready A) (RealGrid.ready B)
  have e := (RelationalTail.same_iff l.1 r.1 l.2 r.2).mpr
    (fun p => (RealGrid.tests (A ⊞ B) p).1)
  exact ⟨⟨l,r,e.1⟩,⟨r,l,e.2⟩⟩

theorem plus_assoc (A B C : Point) :
    ((A ⊞ B) ⊞ C) ≡ₚ (A ⊞ (B ⊞ C)) := by
  have x := identify_sum A B
  have y := identify_sum B C
  let a := RealGrid.ready A
  let b := RealGrid.ready B
  let c := RealGrid.ready C
  have z := rotate_sum a b c
  have f := ((x.1.sum (stay c)).chain z.1).chain ((stay a).sum y.2)
  have g := (((stay a).sum y.1).chain z.2).chain (x.2.sum (stay c))
  exact fun p => ⟨⟨RelationalTail.lower_transfer f.lo.1 f.bound,
      RelationalTail.lower_transfer g.lo.1 g.bound⟩,⟨Stair.Dom.upper g,Stair.Dom.upper f⟩⟩

/-- An exact right piece contributes no new variation defect. -/
theorem defect_splice {F : Data} {X M Y D : Point}
    (l : Division X M) (r : Division M Y) (w : Ready (ordinary F X Y))
    (h : integral (abs_ready (first_part w l r)) ≡ₚ (variation l (first_part w l r) ⊞ D))
    (k : integral (abs_ready (last_part w l r)) ≡ₚ variation r (last_part w l r)) :
    integral (abs_ready w) ≡ₚ (variation (.join l r) w ⊞ D) := by
  have b := integral_sum (abs_ready w) (abs_ready (first_part w l r))
    (abs_ready (last_part w l r))
  refine via (via b (plus_congr h k)) ?_
  refine via (plus_assoc _ _ _) ?_
  exact via (plus_congr (identity _) (commute _ _)) (back (plus_assoc _ _ _))

#print axioms plus_assoc
#print axioms defect_splice
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
