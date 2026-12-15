import RationalDeterminesRepresented1100
import EndpointCutTransport1055
set_option autoImplicit false
namespace PrefixDeterminesIntegral
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point rat)
open RealWindow (Span readings)
open RelationalTail (Supply Lower Upper)
open NamedGraph (Agree)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open NamedCompletedSeams (completed)
open PrimitiveIncrement (difference)
variable {a b x y : Value} {X Y : Point} {G H : Graph}

def Prefix (G H : Graph) (a b : Value) :=
  ∀ y, lt a y → le y b → Agree (ordinary G a y) (ordinary H a y)

private theorem rat_same {x y : Value} (h : AdjacentSplice.Same x y) : CutHost.Same (rat x) (rat y) :=
  fun _=>⟨⟨GaugeReplay.carryLt rfl h,GaugeReplay.carryLt rfl h.symm⟩,
    ⟨GaugeReplay.carryLt h rfl,GaugeReplay.carryLt h.symm rfl⟩⟩

theorem aliases (g : Integrates G a b) {X' Y' : Point} (s : Span a b X Y)
    (x : CutHost.Same X X') (y : CutHost.Same Y Y') :
    Agree (readings G a b X Y) (readings G a b X' Y') := by
  have t := (EndpointCutTransport1055.span_transport x y).mp s
  have r := IntrinsicNamedAddition.self_exact g
  have z := IntrinsicNamedAddition.self_supplied g
  have sl := NamedCompletedSeams.supply g r z s
  have sr := NamedCompletedSeams.supply g r z t
  have p := NamedCompletedSeams.agreement g r z s
  have q := NamedCompletedSeams.agreement g r z t
  have m := RepresentedEditFTC.matching ⟨sl,NamedCompletedSeams.cauchy g r z s⟩
    ⟨sr,NamedCompletedSeams.cauchy g r z t⟩
    (fun _ _ h=>(EndpointCutTransport1055.completed_late_transport x y).mp h)
  exact NamedGraph.trans sr (NamedGraph.trans sl p m) ⟨q.2,q.1⟩

theorem prefix_rep (g : Integrates G a b) (h : Integrates H a b)
    (e : Prefix G H a b) (ay : lt a y) (yb : le y b) :
    Agree (readings G a b (rat a) (rat y)) (readings H a b (rat a) (rat y)) := by
  obtain ⟨gs,gr⟩ := IntrinsicNamedAddition.restrict g (refl _) ay yb
  obtain ⟨hs,hr⟩ := IntrinsicNamedAddition.restrict h (refl _) ay yb
  exact NamedGraph.trans hs.1 (NamedGraph.trans gs.1 ⟨gr.2,gr.1⟩ (e y ay yb)) hr

theorem subtract_prefix (g : Integrates G a b) (l : Span a b (rat a) X) (r : Span a b X Y) :
    Agree (difference (readings G a b (rat a) Y) (readings G a b (rat a) X))
      (readings G a b X Y) := by
  have w : Span a b (rat a) Y := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  have sl := RealWindow.restriction g.1 g.2 l
  have sr := RealWindow.restriction g.1 g.2 r
  have sw := RealWindow.restriction g.1 g.2 w
  exact (PrimitiveIncrement.exact_increment (RealJoin.exact sl.1 sr.1)
    (MixedCriterion.law sl.2) (MixedCriterion.law sr.2) (MixedCriterion.law sw.2)).2.2

theorem intervals (g : Integrates G a b) (h : Integrates H a b)
    (e : Prefix G H a b) : RationalDeterminesRepresented1100.IntervalAgreement G H a b := by
  intro x y ax xy yb
  have ay := TubePatch.larger ax xy
  have yspan := IntrinsicNamedAddition.rational_span (refl _) ay yb
  have xspan := IntrinsicNamedAddition.rational_span ax xy yb
  have q : Agree (readings G a b (rat x) (rat y)) (readings H a b (rat x) (rat y)) := by
    by_cases sx : a.v*x.d<x.v*a.d
    · have xb := Spike.Stack.transV (weak xy) yb
      have ps := IntrinsicNamedAddition.rational_span (refl _) sx xb
      have pg := subtract_prefix g ps xspan
      have ph := subtract_prefix h ps xspan
      have d := PrimitiveIncrement.congr (prefix_rep g h e ay yb) (prefix_rep g h e sx xb)
      have sg := PrimitiveIncrement.supply (RealWindow.restriction g.1 g.2 yspan).1
        (RealWindow.restriction g.1 g.2 ps).1
      have sh := PrimitiveIncrement.supply (RealWindow.restriction h.1 h.2 yspan).1
        (RealWindow.restriction h.1 h.2 ps).1
      exact NamedGraph.trans sh (NamedGraph.trans sg ⟨pg.2,pg.1⟩ d) ph
    · have same := rat_same (anti (order sx) ax)
      have self : CutHost.Same (rat y) (rat y) := fun _=>⟨Iff.rfl,Iff.rfl⟩
      have lg := aliases g xspan same self
      have lh := aliases h xspan same self
      exact NamedGraph.trans (RealWindow.restriction h.1 h.2 yspan).1
        (NamedGraph.trans (RealWindow.restriction g.1 g.2 yspan).1 lg (prefix_rep g h e ay yb)) ⟨lh.2,lh.1⟩
  have u := (IntrinsicNamedAddition.restrict g ax xy yb).2
  have v := (IntrinsicNamedAddition.restrict h ax xy yb).2
  exact NamedGraph.trans (RealWindow.restriction h.1 h.2 xspan).1
    (NamedGraph.trans (RealWindow.restriction g.1 g.2 xspan).1 u q) ⟨v.2,v.1⟩

theorem iff_represented (g : Integrates G a b) (h : Integrates H a b) :
    Prefix G H a b ↔ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) :=
  ⟨fun e=>(RationalDeterminesRepresented1100.equivalent g h).mp (intervals g h e),
    fun e y ay yb=>(RationalDeterminesRepresented1100.equivalent g h).mpr e a y (refl _) ay yb⟩

/-- The second graph's ambient integrability follows from prefix agreement,
    rather than being supplied alongside it. -/
theorem from_supply (g : Integrates G a b) (s : Supply (ordinary H a b))
    (e : Prefix G H a b) :
    Integrates H a b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  have p := e b (OrdinaryTag.supply.mp g.1).1 (refl _)
  have c := (NamedGraph.trans g.1 ⟨p.2,p.1⟩ p).1
  have h : Integrates H a b := ⟨s,CleanCut.cut s c⟩
  exact ⟨h,(iff_represented g h).mp e⟩

#print axioms aliases
#print axioms prefix_rep
#print axioms subtract_prefix
#print axioms intervals
#print axioms iff_represented
#print axioms from_supply
end PrefixDeterminesIntegral
