namespace SelectEvidence07012
variable {W I : Type}

def Fits (see : W → I → Bool) (known : I → Bool) (pick : I → Prop) (w : W) : Prop :=
  ∀ i, pick i → see w i = known i

def Refutes (see : W → I → Bool) (known : I → Bool) (pick : I → Prop)
    (target : W → Prop) : Prop :=
  ∀ w, ¬ target w → ∃ i, pick i ∧ see w i ≠ known i

theorem refutes_gives_no_bad (see : W → I → Bool) (known : I → Bool) (pick : I → Prop)
    (target : W → Prop) (h : Refutes see known pick target) :
    ∀ w, Fits see known pick w → ¬¬ target w := by
  intro w hf hn
  obtain ⟨i, hp, ne⟩ := h w hn
  exact ne (hf i hp)

theorem refutes_gives_effect (see : W → I → Bool) (known : I → Bool) (pick : I → Prop)
    (target : W → Prop) (stable : ∀ w, (¬¬ target w) → target w)
    (h : Refutes see known pick target) :
    ∀ w, Fits see known pick w → target w :=
  fun w hf => stable w (refutes_gives_no_bad see known pick target h w hf)

theorem any_union_keeps_effect (see : W → I → Bool) (known : I → Bool)
    (p q : I → Prop) (target : W → Prop) (h : ∀ w, Fits see known p w → target w) :
    ∀ w, Fits see known (fun i => p i ∨ q i) w → target w :=
  fun w hf => h w (fun i hp => hf i (Or.inl hp))

theorem observable_nonvacuity (see : W → I → Bool) (known : I → Bool)
    (pick : I → Prop) (w : W) (hf : Fits see known pick w) :
    ∃ v, Fits see known pick v := ⟨w,hf⟩

#print axioms refutes_gives_no_bad
#print axioms refutes_gives_effect
#print axioms any_union_keeps_effect
#print axioms observable_nonvacuity
end SelectEvidence07012
