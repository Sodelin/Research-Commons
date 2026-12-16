namespace ExactContextLanguage0700

variable {S A O : Type}

def run (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: as => run step (step s a) as

def Same (step : S → A → S) (see : S → O) (s t : S) : Prop :=
  ∀ w, see (run step s w) = see (run step t w)

theorem same_visible (step : S → A → S) (see : S → O) (s t : S)
    (h : Same step see s t) : see s = see t := h []

theorem same_step (step : S → A → S) (see : S → O) (s t : S) (a : A)
    (h : Same step see s t) : Same step see (step s a) (step t a) :=
  fun w => h (a :: w)

theorem closes_all_contexts (step : S → A → S) (see : S → O)
    (R : S → S → Prop)
    (visible : ∀ s t, R s t → see s = see t)
    (stable : ∀ s t a, R s t → R (step s a) (step t a)) :
    ∀ s t, R s t → Same step see s t := by
  intro s t h w
  induction w generalizing s t with
  | nil => exact visible s t h
  | cons a w ih => exact ih (step s a) (step t a) (stable s t a h)

theorem exact_compression (step : S → A → S) (see : S → O)
    (encode : S → P) (step' : P → A → P) (see' : P → O)
    (commutes : ∀ s a, encode (step s a) = step' (encode s) a)
    (shows : ∀ s, see s = see' (encode s)) :
    ∀ s t, encode s = encode t → Same step see s t :=
  closes_all_contexts step see (fun s t => encode s = encode t)
    (fun s t h => (shows s).trans ((congrArg see' h).trans (shows t).symm))
    (fun s t a h => (commutes s a).trans
      ((congrArg (fun p => step' p a) h).trans (commutes t a).symm))

theorem collision_blocks_exact_compression (step : S → A → S) (see : S → O)
    (encode : S → P) (step' : P → A → P) (see' : P → O)
    (commutes : ∀ s a, encode (step s a) = step' (encode s) a)
    (shows : ∀ s, see s = see' (encode s))
    (s t : S) (w : List A) (h : see (run step s w) ≠ see (run step t w)) :
    encode s ≠ encode t :=
  fun e => h (exact_compression step see encode step' see' commutes shows s t e w)

#print axioms same_visible
#print axioms same_step
#print axioms closes_all_contexts
#print axioms exact_compression
#print axioms collision_blocks_exact_compression
end ExactContextLanguage0700
