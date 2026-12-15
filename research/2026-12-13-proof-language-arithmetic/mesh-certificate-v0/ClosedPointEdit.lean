import EndpointPuncture
import OrdinaryUnboundedPoint
set_option autoImplicit false
namespace ClosedPointEdit
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same same_trans)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open OrdinaryPointEdit (edit)
open SignedOrderCore PairArithmetic

private theorem alias {G : Graph} {B : Value → Prop} {x y : Value}
    (e : Same x y) : ∀ v w, edit x G B v w ↔ edit y G B v w := by
  intro v w
  constructor
  · rintro (⟨n,g⟩|⟨p,b⟩)
    · exact .inl ⟨fun f=>n (same_trans f e.symm),g⟩
    exact .inr ⟨same_trans p e,b⟩
  · rintro (⟨n,g⟩|⟨p,b⟩)
    · exact .inl ⟨fun f=>n (same_trans f e),g⟩
    exact .inr ⟨same_trans p e.symm,b⟩

theorem preserved {G : Graph} {B : Value → Prop} {a m b : Value}
    (ab : lt a b) (am : le a m) (mb : le m b)
    (g : Integrates G a b) (h : SeamSpike.Bounded B) :
    Integrates (edit m G B) a b ∧ SameTests G (edit m G B) a b := by
  have move {x : Value} (e : Same x m) (j : Integrates (edit x G B) a b ∧ SameTests G (edit x G B) a b) :
      Integrates (edit m G B) a b ∧ SameTests G (edit m G B) a b := by
    refine ⟨(OrdinaryPointEdit.congr (alias e)).mp j.1,fun p=>?_⟩
    have v := OrdinaryPointEdit.pointwise (a:=a) (b:=b) (alias (G:=G) (B:=B) e) p
    exact ⟨(j.2 p).1.trans v.1,(j.2 p).2.trans v.2⟩
  by_cases l : a.v*m.d < m.v*a.d
  · by_cases r : m.v*b.d < b.v*m.d
    · have p := OrdinaryPointEdit.interior (B:=B) l r g
      exact ⟨p.1.mpr h,p.2 h⟩
    exact move ((anti mb (order r)).symm) (EndpointPuncture.right_replacement ab g h)
  exact move (anti am (order l)) (EndpointPuncture.left_replacement ab g h)

theorem criterion {G : Graph} {B : Value → Prop} {a m b : Value}
    (ab : lt a b) (am : le a m) (mb : le m b) (g : Integrates G a b) :
    Integrates (edit m G B) a b ↔ SeamSpike.Bounded B := by
  constructor
  · intro t
    obtain ⟨l,u,w⟩ := OrdinaryUnboundedPoint.fiber_bounded am mb t.1 (MixedCriterion.law t.2)
    exact ⟨l,u,fun v p => w v (.inr ⟨rfl,p⟩)⟩
  · exact fun h => (preserved ab am mb g h).1

#print axioms preserved
#print axioms criterion
end ClosedPointEdit
