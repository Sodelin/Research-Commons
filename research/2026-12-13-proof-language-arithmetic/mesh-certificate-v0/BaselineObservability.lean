import ConservativeTags
import SpikeDirected
set_option autoImplicit false
namespace BaselineObservability
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open ConservativeTags (translate)

def SaturatedAt (D : Graph) (t v : Value) := ∃ d, D t d ∧ Same v d

theorem reveal {G D : Graph} {t g d : Value} (base : G t g)
    (unique : ∀ u, G t u → Same u g) :
    translate G D t (add g d) ↔ SaturatedAt D t d := by
  constructor
  · rintro ⟨u, v, hu, hv, eq⟩
    have s := same_trans eq (GaugeReplay.carryAdd (unique u hu) (show Same v v from rfl))
    have z := GaugeReplay.carryAdd s (show Same (neg g) (neg g) from rfl)
    exact ⟨v, hv, same_trans (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel g d).symm
      (same_trans z (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel g v))⟩
  · rintro ⟨v, hv, eq⟩
    exact ⟨g, v, base, hv, GaugeReplay.carryAdd (show Same g g from rfl) eq⟩

theorem indistinguishable {G D E : Graph}
    (unique : ∀ t x y, G t x → G t y → Same x y) :
    (∀ t v, translate G D t v ↔ translate G E t v) ↔
      (∀ t g, G t g → ∀ v, SaturatedAt D t v ↔ SaturatedAt E t v) := by
  constructor
  · intro h t g hg v
    have u := fun x hx => unique t x g hx hg
    exact (reveal (D:=D) hg u).symm.trans ((h t (add g v)).trans (reveal (D:=E) hg u))
  · intro h t v
    constructor
    · rintro ⟨g, d, hg, hd, e⟩
      obtain ⟨w, hw, ew⟩ := (h t g hg d).mp ⟨d, hd, rfl⟩
      exact ⟨g, w, hg, hw, same_trans e (GaugeReplay.carryAdd (show Same g g from rfl) ew)⟩
    · rintro ⟨g, d, hg, hd, e⟩
      obtain ⟨w, hw, ew⟩ := (h t g hg d).mpr ⟨d, hd, rfl⟩
      exact ⟨g, w, hg, hw, same_trans e (GaugeReplay.carryAdd (show Same g g from rfl) ew)⟩

#print axioms reveal
#print axioms indistinguishable
end BaselineObservability
