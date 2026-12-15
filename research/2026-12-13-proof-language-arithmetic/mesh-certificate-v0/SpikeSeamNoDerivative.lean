import SpikeWaveDerivative
import SpikeWaveSeamSplit
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open ClosureTag (Inside)
open MovingWindow (atom)
open ModulusZone (Value)
open RealGrid (guess)
open Spike.Stack.Twin.Stair
open RealWindow (Span)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open RelationalTail (Lower Upper Family Supply)

variable {a b l u p q x y : Value} {T Z W V : Point} {F : Data}

theorem bracket_secants (h : StrictDerivative F a b T Z) (z : Z.L l) (r : Z.U u) :
    ∃ p q, T.L p ∧ T.U q ∧ ∀ X Y, Span a b X Y → X.L p → Y.U q →
      Supply (Stair.slope F a b X Y) ∧ Lower (Stair.slope F a b X Y) l ∧ Upper (Stair.slope F a b X Y) u := by
  obtain ⟨k,hk,e⟩ := MetricChart.slack (RealGrid.supply Z) (RealGrid.lower z) (RealGrid.upper r)
  obtain ⟨m,hm,f⟩ := h k hk
  obtain ⟨i,j,g,d,t⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  refine ⟨i,j,(RealGrid.tests T i).1.mp g,(RealGrid.tests T j).2.mp d,?_⟩
  intro X Y s xi yj
  have xj := CutHost.right.mp (CutHost.trans s.2.1 (CutHost.right.mpr yj))
  have yi := CutHost.left.mp (CutHost.trans (CutHost.left.mpr xi) s.2.1)
  obtain ⟨w,c,_⟩ := f X Y s (t _ (RealGrid.lower xi) (RealGrid.upper xj))
    (t _ (RealGrid.lower yi) (RealGrid.upper yj))
  exact ⟨w.1,e _ c⟩

theorem joint_span (ab : less (rat a) (rat b)) (t : Inside a b T)
    (l₁ : T.L p) (u₁ : T.U q) (l₂ : T.L x) (u₂ : T.U y) :
    ∃ X Y, Span a b X Y ∧ X.L p ∧ Y.U q ∧ X.L x ∧ Y.U y := by
  obtain ⟨i,ti,ip,ix⟩ : ∃ i, T.L i ∧ le p i ∧ le x i := by
    by_cases s : p.v*x.d<x.v*p.d
    · exact ⟨x,l₂,weak s,refl _⟩
    exact ⟨p,l₁,refl _,order s⟩
  obtain ⟨j,tj,jq,jy⟩ : ∃ j, T.U j ∧ le j q ∧ le j y := by
    by_cases s : q.v*y.d<y.v*q.d
    · exact ⟨q,u₁,refl _,weak s⟩
    exact ⟨y,u₂,order s,refl _⟩
  obtain ⟨c,ic,tc⟩ := T.core.left _ ti
  obtain ⟨d,dj,td⟩ := T.core.right _ tj
  obtain ⟨m,n,am,cm,mn,nd,nb⟩ := slit ab t tc td
  have mi : (rat m).L i := TubePatch.smaller ic cm
  have nj : (rat n).U j := TubePatch.larger nd dj
  exact ⟨rat m,rat n,⟨fun _ h => TubePatch.smaller h (weak am),CutHost.embed.mpr mn,
    fun _ h => TubePatch.larger (weak nb) h⟩,CutAudit.down (rat m).core ip mi,
    CutAudit.up (rat n).core jq nj,CutAudit.down (rat m).core ix mi,
    CutAudit.up (rat n).core jy nj⟩

def overlaps (l u : Value) (W : Point) :=
  ∀ x y, W.L x → W.U y → ∃ R : Family, Supply R ∧ Lower R l ∧ Upper R u ∧ Lower R x ∧ Upper R y

theorem shell_transfer (h : StrictDerivative wave (atom 0) (val 0) T Z)
    (z : Z.L l) (r : Z.U u) : Around wave (atom 0) (val 0) T (overlaps l u) := by
  obtain ⟨p,q,i,j,g⟩ := bracket_secants h z r
  refine ⟨p,q,i,j,?_⟩
  rintro V _ t vp vq ⟨n,b,rfl⟩ x y vx vy
  have e : CutHost.Same (level n) (rat (diff n)) := rational_gap _ _
  obtain ⟨c,d,vc,vd,f⟩ := bracket_secants (shell_derivative b)
    ((e x).1.mp vx) ((e y).2.mp vy)
  obtain ⟨X,Y,s,xp,yq,xc,yd⟩ := joint_span (CutHost.embed.mpr (Path.window whole.1)) t vp vq vc vd
  obtain ⟨a,l',u'⟩ := g X Y s xp yq
  exact ⟨_,a,l',u',(f X Y s xc yd).2⟩

theorem overlap_same (h : ∀ l u, Z.L l → Z.U u → overlaps l u W) : CutHost.Same Z W := by
  apply CutHost.tight
  · rintro ⟨p,zp,wp⟩
    obtain ⟨l,zl⟩ := Z.left
    obtain ⟨u,wu⟩ := W.right
    obtain ⟨_,s,_,e,g,_⟩ := h l p zl zp p u wp wu
    exact RelationalTail.disjoint s g e
  · rintro ⟨p,wp,zp⟩
    obtain ⟨l,wl⟩ := W.left
    obtain ⟨u,zu⟩ := Z.right
    obtain ⟨_,s,e,_,_,g⟩ := h p u zp zu l p wl wp
    exact RelationalTail.disjoint s e g

theorem seam_no_strict_derivative (n : Nat) (Z : Point) :
    ¬StrictDerivative wave (atom 0) (val 0) (site (n+1)) Z := by
  intro h
  have meet := fun l u (z : Z.L l) (r : Z.U u) => seam_forces_both n (shell_transfer h z r)
  have e : CutHost.Same Z (level n) := overlap_same (fun l u z r => (meet l u z r).1)
  have f : CutHost.Same Z (level (n+1)) := overlap_same (fun l u z r => (meet l u z r).2)
  exact seam_distinct n (via (back e) f)

#print axioms bracket_secants
#print axioms joint_span
#print axioms shell_transfer
#print axioms overlap_same
#print axioms seam_no_strict_derivative
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
