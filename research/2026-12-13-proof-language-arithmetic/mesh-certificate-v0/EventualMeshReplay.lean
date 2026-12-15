import OrdinaryDirectedUnion
import MovingApproximation
import CanonicalSecant
import OrdinaryCutReplacement
set_option autoImplicit false
namespace EventualMeshReplay
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Lower Upper Sep lower_cutoff)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic

/-- Uniformly late input readings have exact representatives in an arbitrary
    prescribed tail of the smaller or replacement family. -/
def Covers (F G : Family) := ∀ n, ∃ m, ∀ x, Late F m x → ∃ y,Late G n y ∧ Same x y

theorem cauchy {F G : Family} (cover : Covers F G) (g : Cauchy G) : Cauchy F := by
  intro j hj
  obtain ⟨n,b⟩ := g j hj
  obtain ⟨m,c⟩ := cover n
  refine ⟨m,?_⟩
  intro x y hx hy bad
  obtain ⟨u,hu,eu⟩ := c x hx
  obtain ⟨v,hv,ev⟩ := c y hy
  exact b u v hu hv (GaugeReplay.carrySep ev eu bad)

theorem agree {F G : Family} (cover : Covers F G) (g : Cauchy G) :
    NamedGraph.Agree F G := by
  apply MovingApproximation.agreement
  intro j hj
  refine ⟨G,⟨g,g⟩,?_⟩
  intro n
  obtain ⟨m,f⟩ := cover n
  exact ⟨m,fun x h=>let ⟨y,q,r⟩ := f x h;⟨y,q,CanonicalSecant.same_near hj r⟩⟩

theorem preserve {G H : Graph} {a b : Value} (s : Supply (ordinary G a b))
    (cover : Covers (ordinary G a b) (ordinary H a b)) (h : Integrates H a b) :
    Integrates G a b ∧ SameTests G H a b := by
  have c := MixedCriterion.law h.2
  exact ⟨⟨s,CleanCut.cut s (cauchy cover c)⟩,FixedSorted.both s h.1 (agree cover c)⟩

theorem symmetric_iff {G H : Graph} {a b : Value}
    (f : Covers (ordinary G a b) (ordinary H a b))
    (g : Covers (ordinary H a b) (ordinary G a b)) :
    Integrates G a b ↔ Integrates H a b := by
  constructor
  · intro h
    have supply : Supply (ordinary H a b) := fun n =>
      let ⟨m,c⟩ := f n; let ⟨x,e⟩ := h.1 m; let ⟨y,q,_⟩ := c x e; ⟨y,q⟩
    exact (preserve supply g h).1
  · intro h
    have supply : Supply (ordinary G a b) := fun n =>
      let ⟨m,c⟩ := g n; let ⟨x,e⟩ := h.1 m; let ⟨y,q,_⟩ := c x e; ⟨y,q⟩
    exact (preserve supply f h).1

#print axioms cauchy
#print axioms agree
#print axioms preserve
#print axioms symmetric_iff
end EventualMeshReplay
