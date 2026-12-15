import WindowFTC
import OrdinaryFreeSeam
set_option autoImplicit false
namespace RateOnlyFTC
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open WindowRate (rate secant)
open RealGrid (guess)
open MetricChart (Close)
open RealWindow (Span)
open OrdinaryFreeSeam (Integrates)

def Direct (G : Graph) (a b : Value) (T V : Point) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ X Y, Span a b X Y →
      Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Close k (guess V) (rate G a b X Y)

theorem equivalent {G : Graph} {a b : Value} {T V : Point}
    (g : Integrates G a b) : Direct G a b T V ↔ WindowFTC.Limit G a b T V := by
  constructor
  · intro h k hk
    obtain ⟨p,q,lp,uq,bracket⟩ := MetricProbe.tight (RealGrid.supply V) (RealGrid.ready V).2 hk
    obtain ⟨j,hj,slack⟩ := MetricChart.slack (RealGrid.supply V) lp uq
    obtain ⟨m,hm,f⟩ := h j hj
    refine ⟨m,hm,?_⟩
    intro X Y s x y
    obtain ⟨rl,ru⟩ := slack _ (f X Y s x y)
    refine ⟨bracket _ rl ru,?_⟩
    intro Z z
    exact bracket _ ((WindowRate.transport g.1 g.2 s z p).1.mp rl)
      ((WindowRate.transport g.1 g.2 s z q).2.mp ru)
  · intro h k hk
    obtain ⟨m,hm,f⟩ := h k hk
    exact ⟨m,hm,fun X Y s x y=>(f X Y s x y).1⟩

#print axioms equivalent
end RateOnlyFTC
