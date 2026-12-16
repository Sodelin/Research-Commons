import FinitePremiseCertificate0505
import FiniteLocalChecker0505
import FitConsequences0505
set_option autoImplicit false
namespace CoefficientPole.CertificateBridge0505
open FiniteLocalChecker0505 (Tree Forest root premises Valid ValidForest validate)
open FinitePremiseCertificate0505 (Derives Closed)
universe u
variable {A : Type u}
def Local (S : A → Prop) (R : List A → A → Prop) (ps : List A) (x : A) : Prop :=
  R ps x ∨ (ps = [] ∧ S x)
theorem readForest {R : List A → A → Prop} (ps : List A)
    (h : ∀ x, x ∈ ps → ∃ t : Tree A, root t = x ∧ Valid R t) :
    ∃ f : Forest A, premises f = ps ∧ ValidForest R f := by
  induction ps with
  | nil => exact ⟨.nil,rfl,True.intro⟩
  | cons x xs ih =>
    obtain ⟨t,T,V⟩ := h x (.head xs)
    obtain ⟨f,F,W⟩ := ih (fun y p => h y (.tail x p))
    exact ⟨.cons t f,by change root t :: premises f = x :: xs; rw [T,F],⟨V,W⟩⟩
theorem readTree {S : A → Prop} {R : List A → A → Prop} {x : A}
    (d : Derives S R x) : ∃ t : Tree A, root t = x ∧ Valid (Local S R) t := by
  induction d with
  | seed h => exact ⟨.node _ .nil,rfl,⟨.inr ⟨rfl,h⟩,True.intro⟩⟩
  | @step ps y r _ ih =>
    obtain ⟨f,F,V⟩ := readForest ps ih
    exact ⟨.node y f,rfl,⟨.inl (F.symm ▸ r),V⟩⟩
theorem closedLocal {S : A → Prop} {R : List A → A → Prop} {C : A → Prop}
    (h : Closed S R C) : FiniteLocalChecker0505.Closed (Local S R) C :=
  fun ps x l hp => l.elim (fun r => h.2 ps x r hp) (fun s => h.1 x s.2)
theorem checkedIffForced {S : A → Prop} {R : List A → A → Prop}
    [∀ ps x, Decidable (Local S R ps x)] {x : A} :
    (∃ t : Tree A, root t = x ∧ validate (Local S R) t = true) ↔
      FitConsequences0505.Forced (Closed S R) (fun C => C x) := by
  constructor
  · rintro ⟨t,E,T⟩ C h
    exact E ▸ FiniteLocalChecker0505.acceptedSound (closedLocal h) T
  · intro f
    obtain ⟨t,E,V⟩ := readTree (FinitePremiseCertificate0505.iffEveryClosed.mpr f)
    exact ⟨t,E,(FiniteLocalChecker0505.validateCorrect _ _).mpr V⟩
#print axioms readTree
#print axioms checkedIffForced
end CoefficientPole.CertificateBridge0505
