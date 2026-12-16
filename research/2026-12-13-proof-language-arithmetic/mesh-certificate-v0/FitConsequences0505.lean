universe u
namespace FitConsequences0505
variable {W : Type u}
def Possible (C P : W → Prop) : Prop := ∃ x, C x ∧ P x
def Forced (C P : W → Prop) : Prop := ∀ x, C x → P x
def Consistent (C : W → Prop) : Prop := ∃ x, C x
def Split (C P : W → Prop) : Prop := Possible C P ∧ Possible C (fun x => ¬P x)
theorem ruledOut {C P : W → Prop} : ¬ Possible C P ↔ Forced C (fun x => ¬ P x) :=
  ⟨fun h x c p => h ⟨x,c,p⟩, fun h ⟨x,c,p⟩ => h x c p⟩
theorem splitRefutes {C P : W → Prop} (s : Split C P) :
    ¬Forced C P ∧ ¬Forced C (fun x => ¬P x) :=
  ⟨fun f => let ⟨x,c,np⟩ := s.2; np (f x c),
   fun f => let ⟨x,c,p⟩ := s.1; f x c p⟩
theorem forcedHasWitness {C P : W → Prop} (c : Consistent C) (f : Forced C P) :
    Possible C P := let ⟨x,h⟩ := c; ⟨x,h,f x h⟩
theorem emptyIffForcesBoth {C P : W → Prop} :
    (¬Consistent C) ↔ (Forced C P ∧ Forced C (fun x => ¬P x)) :=
  ⟨fun n => ⟨fun x c => False.elim (n ⟨x,c⟩), fun x c _ => n ⟨x,c⟩⟩,
   fun ⟨f,g⟩ ⟨x,c⟩ => g x c (f x c)⟩
theorem forcedStrengthening {C D P : W → Prop} (h : ∀ x, D x → C x)
    (f : Forced C P) : Forced D P := fun x d => f x (h x d)
theorem possibleWeakening {C D P : W → Prop} (h : ∀ x, D x → C x)
    (f : Possible D P) : Possible C P := let ⟨x,d,p⟩ := f; ⟨x,h x d,p⟩
end FitConsequences0505
#print axioms FitConsequences0505.ruledOut
#print axioms FitConsequences0505.emptyIffForcesBoth
#print axioms FitConsequences0505.splitRefutes

namespace FitConsequences0505
variable {W : Type u} {C P : W → Prop}
def Uniform (C P : W → Prop) : Prop := ∀ x y, C x → C y → (P x ↔ P y)
theorem uniformRefutesSplit (u : Uniform C P) : ¬ Split C P :=
  fun ⟨⟨x,c,p⟩,⟨y,d,np⟩⟩ => np ((u x y c d).mp p)
theorem refutesSplitImpliesUniform (n : ¬ Split C P)
    (stable : ∀ x, C x → (¬¬P x) → P x) : Uniform C P :=
  fun x y c d => ⟨fun p => stable y d (fun np => n ⟨⟨x,c,p⟩,⟨y,d,np⟩⟩),
   fun p => stable x c (fun np => n ⟨⟨y,d,p⟩,⟨x,c,np⟩⟩)⟩
theorem reportOneDeterminesAll (u : Uniform C P) (one : Possible C P) : Forced C P :=
  let ⟨x,c,p⟩ := one; fun y d => (u x y c d).mp p
theorem agreeWithKnownFit (u : Uniform C P) {x : W} (c : C x) :
    Forced C P ↔ P x :=
  ⟨fun f => f x c, fun p => reportOneDeterminesAll u ⟨x,c,p⟩⟩
#print axioms refutesSplitImpliesUniform
#print axioms agreeWithKnownFit
end FitConsequences0505
