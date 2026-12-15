import PiecewiseRankCancellation
import DenseGauge
import GaugeBar
import BarTransfer
set_option autoImplicit false
namespace CompletedLocalGauge
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutHost (Point rat)
open ClosureTag (Inside)
open CutAudit (lt Core)
open WindowSlope (le area)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open AdjacentSplice (Same)
open MovingWindow (Near)
open RelationalTail (Sep)
open LocalGaugeCancellation (Local)
open CompactLocalGauge (HasTag)
open CompletedPacket (increment)
open OrdinaryFreeSeam (Integrates)
variable {a b x y : Value} {G : Graph} {P : Value → Value}

/-- Independent strict two-endpoint law of the proposed primitive at a
    represented center, with derivative ordinate represented by V. -/
def PrimitiveLaw (P : Value → Value) (a b : Value) (T V : Point) :=
  ∀ l u, V.L l → V.U u → ∃ p q, T.L p ∧ T.U q ∧
    ∀ x y, le a x → lt x y → le y b → lt p x → lt y q →
      ∃ c, Same (area x y c) (increment P x y) ∧ le l c ∧ le c u

def Completed (G : Graph) (P : Value → Value) (a b : Value) :=
  ∀ T : Point, Inside a b T → ∃ V, WindowFTC.Law G a b T V ∧ PrimitiveLaw P a b T V

private theorem local_dense (d : Dense G x y) : DenseGauge.Dense G x y := by
  intro a b xa by' ab
  obtain ⟨i,ib,ai⟩ := (rat a).core.right _ ab
  obtain ⟨t,v,xt,ty,at',tb,g⟩ := d i a b (transV xa (weak ai)) (transV (weak ib) by') ai ib
  exact ⟨t,weak at',weak tb,v,t,v,g,rfl,rfl⟩

private theorem ball_move {t z w : Value} {n m : Nat} (e : Same w t)
    (h : GaugeConnectivity.Ball n m t z) : GaugeConnectivity.Ball n m w z :=
  ⟨⟨fun q=>h.1.1 (GaugeReplay.carrySep rfl e q),fun q=>h.1.2 (GaugeReplay.carrySep rfl e q)⟩,
    ⟨fun q=>h.2.1 (GaugeReplay.carrySep e rfl q),fun q=>h.2.2 (GaugeReplay.carrySep e rfl q)⟩⟩

theorem charts (h : Completed G P a b) (d : Dense G a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) {j : Int} (hj : 0<j) (n : Nat) :
    GaugeSupremum.Charts x y (HasTag G (Local P a b j)) n := by
  intro L U core left right
  have de := local_dense (FreeReflection.interior d ax xy yb (fun _ _ _ _ p=>p))
  have Tl : ∃ w, L w := let ⟨p,q⟩ := (rat x).left;⟨p,left p q⟩
  have Tu : ∃ w, U w := let ⟨p,q⟩ := (rat y).right;⟨p,right p q⟩
  let T : Point := ⟨L,U,core,Tl,Tu⟩
  have in' : Inside a b T :=
    ⟨fun q e=>left q (TubePatch.smaller e ax),fun q e=>right q (TubePatch.larger yb e)⟩
  obtain ⟨V,g,p⟩ := h T in'
  obtain ⟨v,v'⟩ := V.left
  obtain ⟨w,w'⟩ := V.right
  obtain ⟨l,u,vl,vu,small⟩ := CutMesh.narrow V.core v' w' hj
  obtain ⟨lp,uq,lp',uq',gr⟩ := g l u vl vu
  obtain ⟨xq,yp,xq',yp',pr⟩ := p l u vl vu
  obtain ⟨f,tf,lf,xf⟩ : ∃ f, L f ∧ le lp f ∧ le xq f := by
    by_cases e : lp.v*xq.d<xq.v*lp.d
    · exact ⟨xq,xq',weak e,refl _⟩
    exact ⟨lp,lp',refl _,order e⟩
  obtain ⟨e,te,eu,ey⟩ : ∃ e, U e ∧ le e uq ∧ le e yp := by
    by_cases r : uq.v*yp.d<yp.v*uq.d
    · exact ⟨uq,uq',refl _,weak r⟩
    exact ⟨yp,yp',order r,refl _⟩
  obtain ⟨i,o,t,m,ti,to',xt,ty,z,B,K⟩ := DenseGauge.shrink xy de core left right tf te n
  obtain ⟨v,t',r,gt,tt',_⟩ := z
  have xv : le x t' := GaugeReplay.carryLe rfl tt'.symm xt
  have vy : le t' y := GaugeReplay.carryLe tt'.symm rfl ty
  refine ⟨i,o,t',m,ti,to',xv,vy,⟨r,gt,?_⟩,fun z _ _ iz zo=>ball_move tt' (B z iz zo)⟩
  have inside (z : Value) (p : Near (MixedMesh.stage m) z t') : lt f z ∧ lt z e :=
    K z (fun q=>p.1 (GaugeReplay.carrySep rfl tt'.symm q))
      (fun q=>p.2 (GaugeReplay.carrySep tt'.symm rfl q))
  have tt0 : Near (MixedMesh.stage m) t' t' :=
    let f := fun i=>noLt (refl _) (RelationalTail.pos (positive m) i);⟨f,f⟩
  have ft := inside t' tt0
  obtain ⟨lr,ru⟩ := gr t' r (transV ax xv) (transV vy yb)
    (TubePatch.larger lf ft.1) (TubePatch.smaller ft.2 eu) gt
  intro A B ab AB Bb _ _ A' B'
  have ma := inside A A'
  have mb := inside B ⟨B'.2,B'.1⟩
  obtain ⟨c,h,lc,cu⟩ := pr A B ab AB Bb (TubePatch.larger xf ma.1) (TubePatch.smaller mb.2 ey)
  exact ⟨c,h,fun i=>small (CutMesh.left hj lc (CutMesh.right hj ru i)),
    fun i=>small (CutMesh.left hj lr (CutMesh.right hj cu i))⟩

theorem finite (g : Integrates G a b) (h : Completed G P a b) (bar : GaugeBar.Bar a b) :
    CompactLocalGauge.FiniteCovers G P a b := by
  obtain ⟨ab,d⟩ := OrdinaryTag.supply.mp g.1
  intro j hj n x y ax xy yb
  exact GaugeBar.finite (weak xy) (charts h d ax xy yb hj n) (BarTransfer.transfer ab bar x y)

theorem rational (g : Integrates G a b) (h : Completed G P a b) (bar : GaugeBar.Bar a b) :
    RationalCancellationTransfer.RationalExact G a b (increment P) :=
  CompactLocalGauge.exact P g (finite g h bar)

theorem represented (g : Integrates G a b) (h : Completed G P a b) (bar : GaugeBar.Bar a b)
    {X Y : Point} (s : RealWindow.Span a b X Y)
    (cx : RelationalTail.Cauchy (RationalCancellationTransfer.image P a b X))
    (cy : RelationalTail.Cauchy (RationalCancellationTransfer.image P a b Y)) :
    NamedGraph.Agree (RealWindow.readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) :=
  RationalCancellationTransfer.endpoint P g s (rational g h bar) cx cy

#print axioms charts
#print axioms finite
#print axioms rational
#print axioms represented
end CompletedLocalGauge
