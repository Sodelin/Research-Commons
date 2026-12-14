import CanonicalRate
import SignedQuotient
set_option autoImplicit false
namespace MetricEquivalence
open ModulusZone (Value)
open RelationalTail (Family)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

-- Realizing just the slope cut suffices for the metric converse.
-- No rational supply, graph density or bar-induction premise needed.
theorem metric : PrimitiveRate.Derivative P G a b ↔ MetricProbe.Derivative P G a b := by
  refine ⟨?_,MetricProbe.derivative⟩
  intro h L U d lo hi
  obtain ⟨X,M,V,W,sx,cx,e,sm,cm,c,⟨_,v⟩,⟨_,w⟩,t,j,f⟩ := h L U d lo hi
  obtain ⟨sy,cy,r⟩ := CanonicalCut.realize c v w
  refine ⟨X,M,_,sx,cx,e,sm,cm,sy,cy,(MetricChart.criterion sx cx sy cy).mpr ?_,j,
    (MetricProbe.criterion sx cx sy cy).mpr ?_⟩
  · intro l u vl wu
    obtain ⟨p,q,lp,uq,z⟩ := t l u ((r l).1.mp vl) ((r u).2.mp wu)
    exact ⟨p,q,(e p).1.mpr lp,(e q).2.mpr uq,z⟩
  intro l u vl wu
  obtain ⟨p,q,lp,uq,A,B⟩ := f l u ((r l).1.mp vl) ((r u).2.mp wu)
  exact ⟨p,q,(e p).1.mpr lp,(e q).2.mpr uq,
    fun x ax px lx => A x ax px ((e x).1.mp lx),
    fun y yb yq uy => B y yb yq ((e y).2.mp uy)⟩

theorem signed : PrimitiveRate.Derivative P G a b ↔ SignedQuotient.Derivative P G a b :=
  metric.trans SignedQuotient.derivative.symm

theorem canonical (s : EndpointTest.Supplied P a b) :
    CanonicalRate.Derivative P G a b ↔ SignedQuotient.Derivative P G a b :=
  (CanonicalRate.criterion s).trans signed

#print axioms metric
#print axioms signed
#print axioms canonical
end MetricEquivalence
