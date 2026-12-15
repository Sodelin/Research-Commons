import AnchoredSeamComposition
import RepresentedEditFTC
set_option autoImplicit false
namespace IntrinsicNamedAddition
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutHost (Point rat)
open RealWindow (Span readings)
open RelationalTail (Family Late Cauchy Supply lower_cutoff)
open NamedCompletedSeams (completed Exact Supplied)
open NamedGraph (Agree)
open PiecewiseMesh (pair)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open MixedMesh (stage)
variable {a b x y : Value} {X Y Z : Point} {G H K : Graph}
variable {L R W : Value → Value → Family}

theorem rational_span (ax : le a x) (xy : lt x y) (yb : le y b) :
    Span a b (rat x) (rat y) :=
  ⟨fun _ p=>TubePatch.smaller p ax,CutHost.embed.mpr xy,fun _ q=>TubePatch.larger yb q⟩

theorem embed_late (ax : le a x) (yb : le y b) {n : Nat} {v : Value}
    (m : Late (ordinary G x y) n v) :
    Late (readings G a b (rat x) (rat y)) n v := by
  obtain ⟨i,p,t⟩ := m
  obtain ⟨S,g,e⟩ := RealGrid.embed t (positive i) ax yb
  obtain ⟨j,c⟩ := (RealGrid.complete g).2 (stage i) (positive i)
  exact ⟨i,p,S,g,j,fun w z=>⟨c w v z (e j),c v w (e j) z⟩⟩

theorem restrict (g : Integrates G a b) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Integrates G x y ∧ Agree (ordinary G x y) (readings G a b (rat x) (rat y)) := by
  have d := (OrdinaryTag.supply.mp g.1).2
  have so := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ h=>h)⟩
  have s := RealWindow.restriction g.1 g.2 (rational_span ax xy yb)
  have c := MixedCriterion.law s.2
  have co : Cauchy (ordinary G x y) := by
    intro i hi
    obtain ⟨n,h⟩ := c i hi
    exact ⟨n,fun _ _ u v=>h _ _ (embed_late ax yb u) (embed_late ax yb v)⟩
  exact ⟨⟨so,CleanCut.cut so co⟩,RepresentedEditFTC.matching ⟨so,co⟩ ⟨s.1,c⟩
    (fun _ _=>embed_late ax yb)⟩

/-- All three unrelated encodings of rational span names need only match one
    integrable graph. Additivity follows rather than being an extra premise. -/
theorem from_common (g : Integrates G a b)
    (el : Exact G a b L) (er : Exact G a b R) (ew : Exact G a b W)
    (sl : Supplied a b L) (sr : Supplied a b R) (sw : Supplied a b W) :
    AnchoredSeamComposition.Adds a b L R W := by
  intro x y z ax xy yz zb
  have ay := Spike.Stack.transV ax (weak xy)
  have yb := Spike.Stack.transV (weak yz) zb
  have xz := TubePatch.smaller xy (weak yz)
  obtain ⟨il,al⟩ := restrict g ax xy yb
  obtain ⟨ir,ar⟩ := restrict g ay yz zb
  obtain ⟨iw,aw⟩ := restrict g ax xz zb
  have l := sl x y ax xy yb
  have r := sr y z ay yz zb
  have w := sw x z ax xz zb
  have ml := el x y ax xy yb
  have mr := er y z ay yz zb
  have mw := ew x z ax xz zb
  have ca : Cauchy (L x y) := (NamedGraph.trans il.1 ⟨ml.2,ml.1⟩ ml).1
  have cb : Cauchy (R y z) := (NamedGraph.trans ir.1 ⟨mr.2,mr.1⟩ mr).1
  have cw : Cauchy (W x z) := (NamedGraph.trans iw.1 ⟨mw.2,mw.1⟩ mw).1
  have p := PiecewiseMesh.supply.mpr ⟨l,r⟩
  have eL := NamedGraph.trans il.1 ⟨ml.2,ml.1⟩ al
  have eR := NamedGraph.trans ir.1 ⟨mr.2,mr.1⟩ ar
  have eW := NamedGraph.trans iw.1 ⟨mw.2,mw.1⟩ aw
  have aL := RealWindow.restriction g.1 g.2 (rational_span ax xy yb)
  have aR := RealWindow.restriction g.1 g.2 (rational_span ay yz zb)
  have aW := RealWindow.restriction g.1 g.2 (rational_span ax xz zb)
  have tL := FixedSorted.both l aL.1 eL
  have tR := FixedSorted.both r aR.1 eR
  have tW := FixedSorted.both w aW.1 eW
  have plus := RealJoin.ordinary g.1 g.2 (rational_span ax xy yb) (rational_span ay yz zb)
  apply (RelationalTail.same_iff p w (PiecewiseMesh.close ca cb) cw).mpr
  intro v
  apply ((PiecewiseMesh.addition p (PiecewiseMesh.close ca cb) v).1.trans ?_).trans
    ((plus v).1.symm.trans (tW v).1.symm)
  constructor
  · rintro ⟨u,z,p,q,e⟩
    exact ⟨u,z,(tL u).1.mp p,(tR z).1.mp q,e⟩
  · rintro ⟨u,z,p,q,e⟩
    exact ⟨u,z,(tL u).1.mpr p,(tR z).1.mpr q,e⟩

theorem self_supplied (g : Integrates G a b) : Supplied a b (ordinary G) :=
  fun _ _ ax xy yb=>(restrict g ax xy yb).1.1

theorem self_exact (g : Integrates G a b) : Exact G a b (ordinary G) :=
  fun _ _ ax xy yb=>let c:=MixedCriterion.law (restrict g ax xy yb).1.2; ⟨c,c⟩

theorem completed_without_whole (g : Integrates G a b)
    (el : Exact G a b L) (er : Exact G a b R)
    (sl : Supplied a b L) (sr : Supplied a b R)
    (l : Span a b X Y) (r : Span a b Y Z) :
    Agree (pair (completed a b X Y L) (completed a b Y Z R)) (readings G a b X Z) := by
  have s : Span a b X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  have ew := self_exact g
  have sw := self_supplied g
  have u := AnchoredSeamComposition.agrees g g g el er ew sl sr sw l r
    (from_common g el er ew sl sr sw)
  have v := NamedCompletedSeams.agreement g ew sw s
  exact NamedGraph.trans (NamedCompletedSeams.supply g ew sw s) u ⟨v.2,v.1⟩

/-- Three unrelated integrable graphs need not be ordered by inclusion.
    A common rational splice source is enough, and no additivity is postulated. -/
theorem linked_actual {J : Graph} (g : Integrates G a b) (h : Integrates H a b) (k : Integrates K a b)
    (j : Integrates J a b) (el : Exact G a b L) (er : Exact H a b R) (ew : Exact K a b W)
    (jl : Exact J a b L) (jr : Exact J a b R) (jw : Exact J a b W)
    (sl : Supplied a b L) (sr : Supplied a b R) (sw : Supplied a b W)
    (l : Span a b X Y) (r : Span a b Y Z) :
    MovingSeam.PlusCuts (readings G a b X Y) (readings H a b Y Z) (readings K a b X Z) :=
  AnchoredSeamComposition.actual g h k el er ew sl sr sw l r (from_common j jl jr jw sl sr sw)

#print axioms rational_span
#print axioms embed_late
#print axioms restrict
#print axioms from_common
#print axioms completed_without_whole
#print axioms linked_actual
end IntrinsicNamedAddition
