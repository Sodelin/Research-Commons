import SpikeWaveDerivative
import SpikeWaveTail
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open MovingWindow (atom)
open ModulusZone (Value)
open CutAudit (lt)
open RealGrid (guess Tagged)
open Spike.Stack.Twin.Stair
open OrientedCut (neg involution)
open SignedOrderCore PairArithmetic

/-- Near the accumulation endpoint each actual tag has a small ordinate,
    regardless of how many seams there are in the queried neighborhood. -/
theorem origin_abs_around {q : Value} (h : origin.U q) :
    Around wave (atom 0) (val 0) origin (fun W => (absolute W).U q) := by
  obtain ⟨n, s⟩ := dyadic_cofinal (rat q) (CutHost.embed.mpr h)
  obtain ⟨p, op⟩ := origin.left
  refine ⟨p,val n,op,CutHost.left.mp (dyadic_positive n),?_⟩
  intro V W i _ v w
  have c : Tagged origin V (site n) :=
    ⟨i.1,fun _ r => passU (CutHost.asymm (CutHost.right.mpr v)) r⟩
  have b := (tail_cap_at n V (absolute W) c ⟨W,w,identity _⟩).2
  exact passU b (CutHost.right.mp s)

theorem origin_floor {l : Value} (h : origin.L l) : floorTest wave (atom 0) (val 0) origin l := by
  obtain ⟨p,e,hp⟩ := origin.core.left _ h
  have z : origin.U (neg p) := by
    change (atom 0).v * (neg p).d < (neg p).v * (atom 0).d
    change p.v * (atom 0).d < (atom 0).v * p.d at hp
    change p.v * 1 < 0 * p.d at hp
    change 0 * p.d < (-p.v) * 1
    have j := (gap _ _).mp hp
    rw [zeroTimes, Int.sub_eq_add_neg, comm 0, Int.add_zero] at j
    rw [zeroTimes, timesComm (-p.v) 1, timesNeg, timesComm 1 p.v]
    exact j
  refine ⟨p,e,(origin_abs_around z).map ?_⟩
  intro W w
  have b := w.2
  change W.L (neg (neg p)) at b
  exact Eq.mp (congrArg W.L (involution p)) b

theorem origin_ceil {u : Value} (h : origin.U u) : ceilTest wave (atom 0) (val 0) origin u := by
  obtain ⟨p,e,hp⟩ := origin.core.right _ h
  exact ⟨p,e,(origin_abs_around hp).map (fun _ w => w.1)⟩

/-- The direct bracket interface does not require the center to be
    interior or tagged. Only the tested spans must lie in the original
    window. -/
theorem derivative_from_tests {F : Data} {a b : Value} {T Z : Point}
    (w : RateGate.Ready (ordinary F (rat a) (rat b)))
    (lower : ∀ l, Z.L l → floorTest F a b T l)
    (upper : ∀ u, Z.U u → ceilTest F a b T u) :
    StrictDerivative F a b T Z := by
  intro k hk
  obtain ⟨l,u,vl,vu,bnd⟩ := MetricProbe.tight (RealGrid.supply Z) (RealGrid.ready Z).2 hk
  obtain ⟨p,q,tp,tq,f⟩ := local_tests w (fun _ _ e=>e) w.1
    (lower l ((RealGrid.tests Z l).1.mp vl))
    (upper u ((RealGrid.tests Z u).2.mp vu))
  obtain ⟨m,hm,g⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tq)
  refine ⟨m,hm,?_⟩
  intro X Y z x y
  obtain ⟨r,i,j⟩ := f X Y z ((RealGrid.tests X p).1.mp (g _ x).1)
    ((RealGrid.tests Y q).2.mp (g _ y).2)
  have v := bnd _ i j
  exact ⟨r,v,SignedQuotient.change_side.mp v⟩

/-- At the actual accumulation endpoint the strict two-endpoint derivative
    relative to the closed span is zero; the endpoint is not a tag. -/
theorem origin_derivative : StrictDerivative wave (atom 0) (val 0) origin origin :=
  derivative_from_tests whole (fun _ h => origin_floor h) (fun _ h => origin_ceil h)

#print axioms origin_abs_around
#print axioms origin_floor
#print axioms origin_ceil
#print axioms derivative_from_tests
#print axioms origin_derivative
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
