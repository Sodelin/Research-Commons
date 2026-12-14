import MeshIntrinsic
import JoinAudit
set_option autoImplicit false
namespace MeshEndpoint
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Sep Lower Upper lower_cutoff)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open RationalDensity (Graph Dense Uniform assignment)
open IntrinsicGauge (Assignment Low High)
open IntrinsicReal (Frame acc val ready)
open GaugeBar (Bar)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open RateGate (Ready)
open SegmentFTC (Field Hits proj regular dense)
open SegmentMesh (graph sums)
open PlanarFTC (Vector)
variable {a b x y : Value} {D : Assignment} {G : Graph} {X : Family}

theorem restriction (ab : le a b) (r : Frame D a b)
    (cx : Center a b X) (xb : Agree X (constant b)) (cc : Cauchy (acc r X)) :
    ∀ p, (Lower (acc r X) p ↔ Low D a b p) ∧ (Upper (acc r X) p ↔ High D a b p) := by
  have sr := IntrinsicReal.supply ab r cx
  have v := ready r b ab (refl _)
  have e : Agree (acc r X) (val r b ab (refl _)) := by
    apply (RelationalTail.same_iff sr v.1 cc v.2).mpr
    apply JoinAudit.exact_enough sr v.1 cc v.2
    intro n
    obtain ⟨i,g⟩ := RateGate.tube v (positive n)
    obtain ⟨w,h⟩ := v.1 (n+i)
    exact ⟨w,w,⟨n,Nat.le_refl _,b,ab,refl _,NamedContinuity.close_of_agree xb (positive n),
      g w (lower_cutoff (Nat.le_add_left _ _) h)⟩,lower_cutoff (Nat.le_add_right _ _) h,rfl⟩
  intro p
  have t := FixedSorted.both sr v.1 e p
  have u := (CutHost.name_exact (IntrinsicSeam.point (r a b (refl _) ab (refl _)).2.2)).2.2 p
  exact ⟨t.1.trans u.1,t.2.trans u.2⟩

theorem endpoint (ab : lt a b) (bar : Bar a b) (d : Dense G a b) (u : Uniform G a b)
    (cx : Center a b X) (xb : Agree X (constant b)) :
    let r := RationalDensity.frame ab bar d (RationalDensity.thin (weak ab) d u)
    Ready (acc r X) ∧ ∀ p, (Lower (acc r X) p ↔ Low (assignment G a b) a b p) ∧
      (Upper (acc r X) p ↔ High (assignment G a b) a b p) := by
  have h := RationalDensity.thin (weak ab) d u
  have c : RationalDensity.InDomain a b (Lower X) (Upper X) :=
    ⟨MetricChart.core cx.1 cx.2.1,cx.2.2⟩
  let r := RationalDensity.frame ab bar d h
  obtain ⟨m,hm,f⟩ := IntrinsicReal.coherent r
    (RationalDensity.continuous (weak ab) d h c (fun _ => ⟨Iff.rfl,Iff.rfl⟩)) cx.1
    ⟨RationalDensity.supply h c,RationalDensity.cauchy (weak ab) d c⟩
  have cc := f X cx (NamedContinuity.close_of_agree ⟨cx.2.1,cx.2.1⟩ hm)
  exact ⟨⟨IntrinsicReal.supply (weak ab) r cx,cc⟩,restriction (weak ab) r cx xb cc⟩

theorem segment {F : Field} {p v : Vector}
    (ab : lt a b) (bar : Bar a b) (d : Hits F p v a b)
    (f : Uniform (proj F p v Prod.fst) a b) (g : Uniform (proj F p v Prod.snd) a b)
    (cx : Center a b X) (xb : Agree X (constant b)) (s : Int) (i : Bool) :
    let A := SegmentFTC.accumulation s ab bar d f g X
    let H := if i then A.1 else A.2
    Ready H ∧ Agree (sums s F p v a b i) H := by
  have h : Uniform (graph s F p v i) a b := by
    cases i
    · exact (regular s f g).2
    exact (regular s f g).1
  obtain ⟨r,t⟩ := endpoint ab bar (dense d _) h cx xb
  have w := SegmentMesh.continuous (weak ab) d f g s i
  have eq := (RelationalTail.same_iff w.1 r.1 w.2.1 r.2).mpr
    (fun x => (MeshIntrinsic.segment (weak ab) bar d f g s i x).1.trans (t x).1.symm)
  cases i <;> exact ⟨r,eq⟩
#print axioms restriction
#print axioms endpoint
#print axioms segment
end MeshEndpoint
