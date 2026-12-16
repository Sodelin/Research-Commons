import SwapFromProductSquareCore0428
set_option autoImplicit false
namespace SignedCommutingBlocks0430
variable {A : Type} (mul : A → A → A)
local infixl:70 " ⋆ " => mul

/-- Sliding across adjacent blocks multiplies their crossing signs.
    Only commute the first sign past the next block; no global center. -/
theorem compose (x a b s t : A)
    (assoc : ∀ p q r : A, (p ⋆ q) ⋆ r = p ⋆ (q ⋆ r))
    (L : x ⋆ a = (a ⋆ x) ⋆ s) (R : x ⋆ b = (b ⋆ x) ⋆ t)
    (S : s ⋆ b = b ⋆ s) :
    x ⋆ (a ⋆ b) = ((a ⋆ b) ⋆ x) ⋆ (t ⋆ s) := by
  calc
    x ⋆ (a ⋆ b) = (x ⋆ a) ⋆ b := (assoc x a b).symm
    _ = ((a ⋆ x) ⋆ s) ⋆ b := congrArg (fun u => u ⋆ b) L
    _ = (a ⋆ x) ⋆ (b ⋆ s) := (assoc (a ⋆ x) s b).trans (congrArg (mul (a ⋆ x)) S)
    _ = a ⋆ ((x ⋆ b) ⋆ s) := by
      rewrite [assoc a x _,←assoc x b s]
      rfl
    _ = a ⋆ (((b ⋆ x) ⋆ t) ⋆ s) := congrArg (fun u => a ⋆ (u ⋆ s)) R
    _ = ((a ⋆ b) ⋆ x) ⋆ (t ⋆ s) := by
      repeat' rewrite [assoc]
      rfl

theorem cancelPair (x a b s e : A)
    (assoc : ∀ p q r : A, (p ⋆ q) ⋆ r = p ⋆ (q ⋆ r))
    (right : ∀ p : A, p ⋆ e = p) (ss : s ⋆ s = e)
    (L : x ⋆ a = (a ⋆ x) ⋆ s) (R : x ⋆ b = (b ⋆ x) ⋆ s)
    (S : s ⋆ b = b ⋆ s) :
    x ⋆ (a ⋆ b) = (a ⋆ b) ⋆ x :=
  (compose mul x a b s s assoc L R S).trans
    ((congrArg (mul ((a ⋆ b) ⋆ x)) ss).trans (right _))

def block (e : A) : List A → A
  | [] => e
  | u :: us => u ⋆ block e us

def signs (e s : A) : Bool → A
  | false => e
  | true => s

/-- Parity-only crossing of a whole block. The list is a static
    association certificate, not a time history. -/
theorem blockParity (x s e : A)
    (assoc : ∀ p q r : A, (p ⋆ q) ⋆ r = p ⋆ (q ⋆ r))
    (left : ∀ p : A, e ⋆ p = p) (right : ∀ p : A, p ⋆ e = p) (ss : s ⋆ s = e) :
    ∀ w : List A,
      (∀ a, a ∈ w → x ⋆ a = (a ⋆ x) ⋆ s) →
      (∀ a, a ∈ w → s ⋆ a = a ⋆ s) →
      s ⋆ block mul e w = block mul e w ⋆ s ∧
      x ⋆ block mul e w = (block mul e w ⋆ x) ⋆ signs e s (w.foldr (fun _ b => !b) false) := by
  intro w
  induction w with
  | nil =>
    intro _ _
    exact ⟨(right s).trans (left s).symm,
      (right x).trans ((congrArg (fun p => p ⋆ e) (left x)).trans (right x)).symm⟩
  | cons u us IH =>
    intro cross commute
    have U := commute u (List.mem_cons_self ..)
    obtain ⟨W,Q⟩ := IH (fun b H => cross b (List.mem_cons_of_mem _ H))
      (fun b H => commute b (List.mem_cons_of_mem _ H))
    refine ⟨?_,?_⟩
    · change s ⋆ (u ⋆ block mul e us) = (u ⋆ block mul e us) ⋆ s
      rewrite [←assoc s u _, U,assoc u s _,W,←assoc u _ s]
      rfl
    · have C := compose mul x u (block mul e us) s (signs e s (us.foldr (fun _ b => !b) false))
          assoc (cross u (List.mem_cons_self ..)) Q W
      change x ⋆ (u ⋆ block mul e us) = ((u ⋆ block mul e us) ⋆ x) ⋆
        signs e s (!(us.foldr (fun _ b => !b) false))
      refine C.trans (congrArg (mul ((u ⋆ block mul e us) ⋆ x)) ?_)
      generalize us.foldr (fun _ b => !b) false = b
      cases b
      · exact left s
      · exact ss

#print axioms compose
#print axioms cancelPair
#print axioms blockParity
end SignedCommutingBlocks0430
