import CofinalChartOrder
set_option autoImplicit false
namespace CofinalChartSemantic
open ModulusZone (Value)
open ClosureTag (Inside)
open CutHost (Point)
open RelationalTail (Late)
open NamedGraph (Agree)
open CofinalChart (Chart forward inverse)
variable {f : Value→Value} {a b : Value} {X Y : Point}

private theorem transfer (p : CutHost.Same X Y) {n : Nat} {w : Value}
    (h : Late (CofinalChart.image f a b X) n w) : Late (CofinalChart.image f a b Y) n w := by
  obtain ⟨x,e,rfl⟩ := CofinalChart.image_late.mp h
  exact CofinalChart.image_late.mpr ⟨x,(EndpointCutTransport1055.late_restrict p).mp e,rfl⟩

theorem forward_equal (c : Chart f a b) (x : Inside a b X) (y : Inside a b Y) :
    CutHost.Same (forward c X x) (forward c Y y) ↔ CutHost.Same X Y := by
  refine ⟨CofinalChart.injective c x y,?_⟩
  intro s
  have p := CofinalChart.image_ready c x
  have q := CofinalChart.image_ready c y
  have e := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨z,h⟩ := p.1 n
      exact ⟨z,z,h,transfer s h,rfl⟩))
  exact FixedSorted.both p.1 q.1 e

private theorem pt_trans {A B C : Point}
    (h : CutHost.Same A B) (e : CutHost.Same B C) : CutHost.Same A C :=
  fun p=>⟨(h p).1.trans (e p).1,(h p).2.trans (e p).2⟩

private theorem pt_sym {A B : Point} (p : CutHost.Same A B) : CutHost.Same B A :=
  fun q=>⟨(p q).1.symm,(p q).2.symm⟩

theorem inverse_equal (c : Chart f a b) (x : Inside (f a) (f b) X) (y : Inside (f a) (f b) Y) :
    CutHost.Same (inverse c X x) (inverse c Y y) ↔ CutHost.Same X Y := by
  have p := forward_equal c (CofinalChart.inverse_inside c x) (CofinalChart.inverse_inside c y)
  exact ⟨fun h=>pt_trans (pt_sym (CofinalChart.onto c x)) (pt_trans (p.mpr h) (CofinalChart.onto c y)),
    fun h=>p.mp (pt_trans (CofinalChart.onto c x) (pt_trans h (pt_sym (CofinalChart.onto c y))))⟩

#print axioms forward_equal
#print axioms inverse_equal
end CofinalChartSemantic
