universe u v w
namespace JoinObservations0500
variable {W : Type u} {I : Type v} {A : I → Type w}
def See (R : (i : I) → W → A i → Prop) (H : W → Prop) (i : I) (a : A i) : Prop :=
  ∃ x, H x ∧ R i x a
def Join (R : (i : I) → W → A i → Prop) (H : W → Prop) (x : W) : Prop :=
  ∀ i a, R i x a → See R H i a
theorem wholeIntoJoin {R : (i : I) → W → A i → Prop} {H : W → Prop} {x : W}
    (h : H x) : Join R H x := fun _ _ r => ⟨x, h, r⟩
theorem viewsPreserved {R : (i : I) → W → A i → Prop} {H : W → Prop} (i : I) (a : A i) :
    See R (Join R H) i a ↔ See R H i a :=
  ⟨fun ⟨_, j, r⟩ => j i a r, fun ⟨x, h, r⟩ => ⟨x, wholeIntoJoin h, r⟩⟩
theorem largestCompatible {R : (i : I) → W → A i → Prop} {H C : W → Prop}
    (h : ∀ i a, See R C i a → See R H i a) {x : W} (c : C x) : Join R H x :=
  fun i a r => h i a ⟨x, c, r⟩
theorem exactRecovery {R : (i : I) → W → A i → Prop} {H : W → Prop} :
    (∀ C : W → Prop, (∀ i a, See R C i a ↔ See R H i a) → ∀ x, C x → H x) ↔
      (∀ x, Join R H x → H x) :=
  ⟨fun h => h (Join R H) viewsPreserved,
   fun h _ v _ c => h _ (largestCompatible (fun i a => (v i a).mp) c)⟩
#print axioms viewsPreserved
#print axioms exactRecovery
end JoinObservations0500

namespace ParityViews0500
open JoinObservations0500
abbrev Cube := Bool × Bool × Bool
inductive View where | xy | xz | yz
def read : View → Cube → Bool × Bool
  | .xy, (x,y,_) => (x,y)
  | .xz, (x,_,z) => (x,z)
  | .yz, (_,y,z) => (y,z)
def report (v : View) (x : Cube) (p : Bool × Bool) : Prop := read v x = p
def tag (x : Cube) : Bool := (x.1 ^^ x.2.1) ^^ x.2.2
def wave (t : Bool) (x : Cube) : Prop := tag x = t
def fill : View → Bool → Bool → Bool → Cube
  | .xy, t, a, b => (a, b, (a ^^ b) ^^ t)
  | .xz, t, a, b => (a, (a ^^ b) ^^ t, b)
  | .yz, t, a, b => ((a ^^ b) ^^ t, a, b)
theorem fullView (t : Bool) (v : View) (p : Bool × Bool) :
    See report (wave t) v p := by
  rcases p with ⟨a,b⟩
  refine ⟨fill v t a b, ?_, ?_⟩
  · cases v <;> cases t <;> cases a <;> cases b <;> rfl
  · cases v <;> rfl
theorem sameViews (v : View) (p : Bool × Bool) :
    See report (wave false) v p ↔ See report (wave true) v p :=
  ⟨fun _ => fullView true v p, fun _ => fullView false v p⟩
theorem disjoint (x : Cube) : ¬ (wave false x ∧ wave true x) :=
  fun ⟨a,b⟩ => Bool.noConfusion (a.symm.trans b)
theorem allReconstructions (t : Bool) (x : Cube) : Join report (wave t) x :=
  fun v p _ => fullView t v p
#print axioms sameViews
#print axioms disjoint
#print axioms allReconstructions
end ParityViews0500

namespace JoinObservations0500
variable {W : Type u} {I : Type v} {A : I → Type w}
def Rebuild (R : (i : I) → W → A i → Prop) (E : (i : I) → A i → Prop)
    (x : W) : Prop := ∀ i a, R i x a → E i a
theorem readRebuild {R : (i : I) → W → A i → Prop} {C : W → Prop}
    {E : (i : I) → A i → Prop} :
    (∀ i a, See R C i a → E i a) ↔ (∀ x, C x → Rebuild R E x) :=
  ⟨fun h x c i a r => h i a ⟨x, c, r⟩,
   fun h i a ⟨x,c,r⟩ => h x c i a r⟩
#print axioms readRebuild
end JoinObservations0500
