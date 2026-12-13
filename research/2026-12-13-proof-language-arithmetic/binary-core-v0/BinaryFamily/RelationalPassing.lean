import Init

namespace RelationalPassing

/-- A wire relation describes what can pass, not how to compute it. -/
def Through {A B C : Type} (first : A → B → Prop) (next : B → C → Prop)
    (a : A) (c : C) : Prop :=
  ∃ b, first a b ∧ next b c

/-- The seam can be moved in either direction by repackaging the same
    witnesses. This has no syntax recursion or equality premise. -/
theorem moveSeam {A B C D : Type} (f : A → B → Prop) (g : B → C → Prop)
    (h : C → D → Prop) (a : A) (d : D) :
    Through (Through f g) h a d ↔ Through f (Through g h) a d :=
  ⟨fun ⟨c, ⟨b, fb, gc⟩, hd⟩ => ⟨b, fb, c, gc, hd⟩,
   fun ⟨b, fb, c, gc, hd⟩ => ⟨c, ⟨b, fb, gc⟩, hd⟩⟩

/-- Swap wire endpoints without computing an inverse. -/
def Reverse {A B : Type} (f : A → B → Prop) (b : B) (a : A) : Prop := f a b

theorem reverseThrough {A B C : Type} (f : A → B → Prop)
    (g : B → C → Prop) (c : C) (a : A) :
    Reverse (Through f g) c a ↔ Through (Reverse g) (Reverse f) c a :=
  ⟨fun ⟨b, fb, gc⟩ => ⟨b, gc, fb⟩, fun ⟨b, gc, fb⟩ => ⟨b, fb, gc⟩⟩

/-- If each stage preserves the supplied distinctions backwards, fusion
    does too. No assumptions about the carriers being freely generated. -/
theorem reflectThrough {A B C : Type} (ma : A → A → Prop)
    (mb : B → B → Prop) (mc : C → C → Prop)
    (f : A → B → Prop) (g : B → C → Prop)
    (hf : ∀ {a a' b b'}, f a b → f a' b' → mb b b' → ma a a')
    (hg : ∀ {b b' c c'}, g b c → g b' c' → mc c c' → mb b b')
    {a a' c c'} (u : Through f g a c) (v : Through f g a' c') (obs : mc c c') :
    ma a a' :=
  match u, v with
  | ⟨_, fb, gc⟩, ⟨_, fb', gc'⟩ => hf fb fb' (hg gc gc' obs)

#print axioms moveSeam
#print axioms reverseThrough
#print axioms reflectThrough
end RelationalPassing
