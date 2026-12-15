import SpikeSeamUnique
import SpikeDifferential
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat)
open MovingWindow (atom)
open CutAudit (lt)
open RealGrid (guess)
open Spike.Stack.Twin.Stair

theorem shell_neighborhood {n : Nat} {T : Point} (h : Shell n T) :
    Around wave (atom 0) (val 0) T (fun W => CutHost.Same W (rat (diff n))) := by
  refine ⟨val (n+1),val n,CutHost.left.mp h.1,CutHost.right.mp h.2,?_⟩
  intro V W _ l u g
  have s := CutHost.left.mpr l
  have t := CutHost.right.mpr u
  exact fixed n V W
    ⟨fun _ e => passL (fun j => CutHost.asymm s j) e,
     fun _ e => passU (fun j => CutHost.asymm t j) e⟩ g

/-- The primitive of the actual alternating wave has exact strict
two-endpoint derivative on each open shell, in the original ambient
window, without assigning a value at either shell boundary. -/
theorem shell_derivative {n : Nat} {T : Point} (h : Shell n T) :
    StrictDerivative wave (atom 0) (val 0) T (rat (diff n)) := by
  let Z := rat (diff n)
  have d := shell_neighborhood h
  intro k hk
  obtain ⟨l,u,vl,vu,bnd⟩ := MetricProbe.tight (RealGrid.supply Z) (RealGrid.ready Z).2 hk
  have fl : floorTest wave (atom 0) (val 0) T l := by
    obtain ⟨p,a,b⟩ := Z.core.left l ((RealGrid.tests Z l).1.mp vl)
    exact ⟨p,a,d.map (fun W e => (e p).1.mpr b)⟩
  have ce : ceilTest wave (atom 0) (val 0) T u := by
    obtain ⟨q,a,b⟩ := Z.core.right u ((RealGrid.tests Z u).2.mp vu)
    exact ⟨q,a,d.map (fun W e => (e q).2.mpr b)⟩
  obtain ⟨p,q,tp,tq,f⟩ := local_tests whole (fun _ _ e=>e) whole.1 fl ce
  obtain ⟨m,hm,g⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tq)
  refine ⟨m,hm,?_⟩
  intro X Y z x y
  obtain ⟨r,i,j⟩ := f X Y z ((RealGrid.tests X p).1.mp (g _ x).1)
    ((RealGrid.tests Y q).2.mp (g _ y).2)
  have v := bnd _ i j
  exact ⟨r,v,SignedQuotient.change_side.mp v⟩

#print axioms shell_neighborhood
#print axioms shell_derivative
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
