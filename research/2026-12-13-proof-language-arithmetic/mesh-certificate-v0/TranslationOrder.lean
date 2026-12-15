import VisibleConservative
set_option autoImplicit false
namespace TranslationOrder
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open ConservativeTags (translate)
open Spike.Stack (assoc symV)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)

theorem swap (G D E : Graph) (t v : Value) :
    translate (translate G D) E t v ↔ translate (translate G E) D t v := by
  have step (A B : Graph) :
      translate (translate G A) B t v → translate (translate G B) A t v := by
    rintro ⟨u,e,⟨g,d,hg,hd,h⟩,he,k⟩
    refine ⟨add g e,d,⟨g,e,hg,he,rfl⟩,hd,same_trans k ?_⟩
    apply same_trans (GaugeReplay.carryAdd h (show Same e e from rfl))
    rw [assoc, assoc, symV d e]
    rfl
  exact ⟨step D E,step E D⟩

theorem reassociate (G D E : Graph) (t v : Value) :
    translate (translate G D) E t v ↔ translate G (translate D E) t v := by
  constructor
  · rintro ⟨u,e,⟨g,d,hg,hd,h⟩,he,k⟩
    refine ⟨g,add d e,hg,⟨d,e,hd,he,rfl⟩,same_trans k ?_⟩
    rw [←assoc]
    exact GaugeReplay.carryAdd h rfl
  · rintro ⟨g,u,hg,⟨d,e,hd,he,h⟩,k⟩
    refine ⟨add g d,e,⟨g,d,hg,hd,rfl⟩,he,same_trans k ?_⟩
    rw [assoc]
    exact GaugeReplay.carryAdd rfl h

theorem swap_tests (G D E : Graph) (a b : Value) :
    SameTests (translate (translate G D) E) (translate (translate G E) D) a b :=
  OrdinaryPointEdit.pointwise (swap G D E)

theorem swap_integrates (G D E : Graph) (a b : Value) :
    Integrates (translate (translate G D) E) a b ↔
      Integrates (translate (translate G E) D) a b :=
  OrdinaryPointEdit.congr (swap G D E)

#print axioms swap
#print axioms reassociate
#print axioms swap_tests
#print axioms swap_integrates
end TranslationOrder
