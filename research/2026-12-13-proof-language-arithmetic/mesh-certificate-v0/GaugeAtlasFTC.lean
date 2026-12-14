import GaugeAtlas
set_option autoImplicit false
namespace GaugeAtlasFTC
open ModulusZone (Value)
open RelationalTail
open AdjacentSplice (Same Sat)
open ReverseLocal (atPoint)
open GaugeWindow (gauge increment)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

def AtlasDerivative (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, ∀ hj : 0<j, ∃ R : Value → Nat → Prop,
    (∀ n, GaugeAtlas.Atlas a b R n) ∧ (∃ m, R b m) ∧
    (∀ x y m, R x m → Same x y → R y m) ∧ (∀ x m, R x m → ∃ y, Sat G x y) ∧
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l<r → (t=l ∨ t=r) →
    ∀ m, R ⟨t,D,d⟩ m → (Int.ofNat m+1)*(r-l)<D →
    Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    let W := PrimitiveIncrement.difference (atPoint P ⟨r,D,d⟩) (atPoint P ⟨l,D,d⟩)
    Lower W (EndpointTest.low d s hj (r-l) v) ∧ Upper W (EndpointTest.high d s hj (r-l) v)

theorem adapted (ab : WindowSlope.le a b) (h : AtlasDerivative P G a b) :
    GaugeWindow.Adapted P G a b := by
  intro j hj
  obtain ⟨R,atlas,rb,stable,supply,tests⟩ := h j hj
  exact ⟨R,GaugeAtlas.cover ab atlas rb stable supply,tests⟩

theorem reverse (ab : WindowSlope.le a b) (h : AtlasDerivative P G a b)
    (sp : EndpointTest.Supplied P a b) (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) :
    Cauchy (gauge P G a b) ∧ CutShape.IsCut (gauge P G a b) ∧
    ∀ p, (Lower (gauge P G a b) p ↔ Lower (increment P a b) p) ∧
      (Upper (gauge P G a b) p ↔ Upper (increment P a b) p) :=
  GaugeWindow.adapted_reverse ab (adapted ab h) sp cl cr

#print axioms adapted
#print axioms reverse
end GaugeAtlasFTC
