import IntendedSeparators0546
import FinitePremiseCertificate0505
set_option autoImplicit false
namespace FiniteBasisClosure0551
open IntendedSeparators0546 (Closure Includes)
open FinitePremiseCertificate0505 (Derives Closed)
universe u
variable {A : Type u}
def ValidRule (C : Closure A) (ps : List A) (q : A) : Prop := C.close (fun x => x ∈ ps) q
def Finitary (C : Closure A) : Prop :=
  ∀ S q, C.close S q → ∃ ps : List A, (∀ x, x ∈ ps → S x) ∧ ValidRule C ps q
theorem ruleSound (C : Closure A) (S : A → Prop) {q : A}
    (d : Derives S (ValidRule C) q) : C.close S q := by
  apply FinitePremiseCertificate0505.sound (C:=C.close S) _ d
  exact ⟨C.extensive S,fun ps _ r h => C.idempotent S _ (C.monotone h _ r)⟩
private theorem inEither {x : A} (l r : List A) (m : x ∈ l++r) :
    x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => exact .inr m
  | cons a l ih =>
    cases m with
    | head => exact .inl (.head _)
    | tail _ u =>
      rcases ih u with h|h
      · exact .inl (.tail _ h)
      · exact .inr h
theorem collect {S : A → Prop} {C : Closure A} (ps : List A)
    (h : ∀ p, p ∈ ps → ∃ l : List A, (∀ x, x ∈ l → S x) ∧ ValidRule C l p) :
    ∃ l : List A, (∀ x, x ∈ l → S x) ∧ (∀ p, p ∈ ps → ValidRule C l p) := by
  induction ps with
  | nil => exact ⟨[],fun _ m => False.elim (List.not_mem_nil m),
      fun _ m => False.elim (List.not_mem_nil m)⟩
  | cons p ps ih =>
    obtain ⟨l,L,V⟩ := h p (.head ps)
    obtain ⟨r,R,W⟩ := ih (fun x m => h x (.tail p m))
    refine ⟨l++r,fun x m => (inEither l r m).elim (L x) (R x),?_⟩
    have J {x} : ValidRule C l x → ValidRule C (l++r) x :=
      (C.monotone (fun _ => List.mem_append_left r)) _
    have K {x} : ValidRule C r x → ValidRule C (l++r) x :=
      (C.monotone (fun _ => List.mem_append_right l)) _
    intro x m
    cases m with
    | head => exact J V
    | tail _ h => exact K (W x h)
theorem finiteSupport {C : Closure A} {S : A → Prop} {q : A}
    (D : Derives S (ValidRule C) q) :
    ∃ l : List A, (∀ x, x ∈ l → S x) ∧ ValidRule C l q := by
  induction D with
  | seed h =>
    refine ⟨[_],?_ , C.extensive _ _ (.head [])⟩
    intro x e
    cases e with
    | head => exact h
    | tail _ m => exact False.elim (List.not_mem_nil m)
  | @step ps x r _ ih =>
    obtain ⟨l,L,V⟩ := collect ps ih
    exact ⟨l,L,C.idempotent _ x (C.monotone V x r)⟩
theorem agreesIff (C : Closure A) :
    Finitary C ↔ ∀ S q, C.close S q ↔ Derives S (ValidRule C) q :=
  ⟨fun fin S q => ⟨fun p => let ⟨_,h,r⟩ := fin S q p; .step r (fun x m => .seed (h x m)),
    ruleSound C S⟩,
   fun all S q p => finiteSupport ((all S q).mp p)⟩
#print axioms ruleSound
#print axioms finiteSupport
#print axioms agreesIff
end FiniteBasisClosure0551
