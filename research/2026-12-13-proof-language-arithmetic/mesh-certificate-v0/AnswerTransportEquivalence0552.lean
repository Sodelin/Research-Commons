set_option autoImplicit false
namespace AnswerTransportEquivalence0552
universe u v
variable {W : Type u} {O : Type v}
inductive Reach (Step : W → W → Prop) (start : W) : W → Prop where
  | here : Reach Step start start
  | next {x y} : Reach Step start x → Step x y → Reach Step start y
def Known (read : W → O) (P : W → Prop) : Prop :=
  ∀ x y, read x = read y → P x → P y
def Preserved (Step : W → W → Prop) (P : W → Prop) : Prop :=
  ∀ x y, Step x y → P x → P y
theorem route {S : W → W → Prop} {P : W → Prop} {x y : W}
    (H : Preserved S P) (p : Reach S x y) (h : P x) : P y := by
  induction p with
  | here => exact h
  | next r e ih => exact H _ _ e ih
theorem reachWithin {read : W → O} {S : W → W → Prop}
    (H : ∀ (P : W → Prop), Known read P → Preserved S P)
    {x y : W} (p : Reach S x y) : read x = read y := by
  let t := fun z => read x = read z
  have K : Known read t := fun _ _ E R => R.trans E
  exact route (P:=t) (H t K) p rfl
theorem reachCovers {read : W → O} {S : W → W → Prop}
    (H : ∀ (P : W → Prop), Preserved S P → Known read P)
    {x y : W} (p : read x = read y) : Reach S x y :=
  H (Reach S x) (fun _ _ e h => .next h e) x y p .here
theorem exactAgreement {read : W → O} {S : W → W → Prop} :
    (∀ (P : W → Prop), Known read P ↔ Preserved S P) ↔
    (∀ x y, Reach S x y ↔ read x = read y) := by
  constructor
  · intro H x y
    exact ⟨reachWithin (fun P => (H P).mp),reachCovers (fun P => (H P).mpr)⟩
  · intro H P
    exact ⟨fun K x y e p => K x y ((H x y).mp (.next .here e)) p,
      fun K x y e p => route K ((H x y).mpr e) p⟩
#print axioms reachWithin
#print axioms reachCovers
#print axioms exactAgreement
end AnswerTransportEquivalence0552
