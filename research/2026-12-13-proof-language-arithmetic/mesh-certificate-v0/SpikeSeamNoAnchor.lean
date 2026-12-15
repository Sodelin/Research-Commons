import SpikeSeamNoDerivative
import SpikeAnchored
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open MovingWindow (atom)
open ModulusZone (Value)
open RealGrid (guess)
open Spike.Stack.Twin.Stair
open RealWindow (Span)
open SignedOrderCore PairArithmetic
open MetricChart (Close)
open RelationalTail (Lower Upper Family Supply)

def exactAverage (X Y A : Point) :=
  let R := Stair.slope wave (atom 0) (val 0) X Y
  Dom (guess A) R ∧ Dom R (guess A)

theorem shell_average {X Y : Point} (n : Nat) (s : Span (atom 0) (val 0) X Y)
    (l : ¬less X (site (n+1))) (r : ¬less (site n) Y) : exactAverage X Y (level n) := by
  apply enclose_slope whole s
  intro T W h g
  have t : RealGrid.Tagged (site (n+1)) T (site n) :=
    ⟨fun _ a => h.1 _ (passL l a),fun _ a => h.2 _ (passU r a)⟩
  rw [exact_level t g]
  exact ⟨fun e => CutHost.asymm e e,fun e => CutHost.asymm e e⟩

theorem paired_anchors (n : Nat) {m : Int} (hm : 0 < m) :
    ∃ x y : Value,
      Span (atom 0) (val 0) (rat x) (site (n+1)) ∧
      Span (atom 0) (val 0) (site (n+1)) (rat y) ∧
      Close m (guess (site (n+1))) (guess (rat x)) ∧
      Close m (guess (site (n+1))) (guess (rat y)) ∧
      exactAverage (rat x) (site (n+1)) (level (n+1)) ∧
      exactAverage (site (n+1)) (rat y) (level n) := by
  let T := site (n+1)
  obtain ⟨i,o,c,e,t⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  have ti := (RealGrid.tests T i).1.mp c
  have to' := (RealGrid.tests T o).2.mp e
  have a : less (site (n+2)) T := dyadic_decrease (n+1)
  have b : less T (site n) := dyadic_decrease n
  obtain ⟨u,x,au,iu,ux,_,tx⟩ := slit a (last a) ti to'
  obtain ⟨y,v,ty,_,yv,vo,bv⟩ := slit b (first b) ti to'
  have xt := CutHost.left.mpr tx
  have tY := CutHost.right.mpr ty
  have ax := CutHost.trans (CutHost.right.mpr au) (CutHost.embed.mpr ux)
  have yb := CutHost.trans (CutHost.embed.mpr yv) (CutHost.left.mpr bv)
  have gl := CutHost.asymm (CutHost.trans (dyadic_positive (n+2)) ax)
  have gu : ¬less (site 0) (rat y) := fun j => anti (Nat.zero_le n) (CutHost.trans j yb)
  have l : Span (atom 0) (val 0) (rat x) T :=
    ⟨fun _ h => passL gl h,xt,fun _ h => passU (anti (Nat.zero_le (n+1))) h⟩
  have r : Span (atom 0) (val 0) T (rat y) :=
    ⟨fun _ h => passL (CutHost.asymm (dyadic_positive (n+1))) h,tY,fun _ h => passU gu h⟩
  exact ⟨x,y,l,r,
    t _ (RealGrid.lower (X:=rat x) (TubePatch.larger iu ux)) (RealGrid.upper (to_right xt to')),
    t _ (RealGrid.lower (to_left tY ti)) (RealGrid.upper (X:=rat y) (TubePatch.smaller yv vo)),
    shell_average (n+1) l (CutHost.asymm ax) (fun z => CutHost.asymm z z),
    shell_average n r (fun z => CutHost.asymm z z) (CutHost.asymm yb)⟩

theorem anchor_overlap {X Y A : Point} {l u : Value} (k : exactAverage X Y A)
    (h : Lower (Stair.slope wave (atom 0) (val 0) X Y) l ∧
      Upper (Stair.slope wave (atom 0) (val 0) X Y) u) : overlaps l u A := by
  intro x y ax ay
  exact ⟨_,k.1.hi.1,h.1,h.2,RelationalTail.lower_transfer k.1.lo.1 k.1.bound
    (RealGrid.lower ax),Dom.upper k.2 (RealGrid.upper ay)⟩

theorem seam_no_anchored (n : Nat) (Z : Point) :
    ¬Anchored wave (atom 0) (val 0) (site (n+1)) Z := by
  intro h
  have meet : ∀ l u, Z.L l → Z.U u → overlaps l u (level n) ∧ overlaps l u (level (n+1)) := by
    intro l u zl zu
    obtain ⟨k,hk,g⟩ := MetricChart.slack (RealGrid.supply Z) (RealGrid.lower zl) (RealGrid.upper zu)
    obtain ⟨m,hm,f⟩ := h k hk
    obtain ⟨x,y,L,R,c,d,p,q⟩ := paired_anchors n hm
    exact ⟨anchor_overlap q (g _ (f _ (.inr R) d)),
      anchor_overlap p (g _ (SignedQuotient.change_side.mp (f _ (.inl L) c)))⟩
  have e : CutHost.Same Z (level n) := overlap_same (fun l u z r => (meet l u z r).1)
  have f : CutHost.Same Z (level (n+1)) := overlap_same (fun l u z r => (meet l u z r).2)
  exact seam_distinct n (via (back e) f)

#print axioms shell_average
#print axioms paired_anchors
#print axioms anchor_overlap
#print axioms seam_no_anchored
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
