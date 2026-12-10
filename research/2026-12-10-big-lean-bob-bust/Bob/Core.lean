namespace Bob

universe u v
variable {I : Type u} {X : Type v}

def foldOps (op : I → X → X) : List I → X → X
  | [], x => x
  | i :: is, x => foldOps op is (op i x)

theorem foldOps_fixed (op : I → X → X) (z : X)
    (hz : ∀ i, op i z = z) (is : List I) :
    foldOps op is z = z := by
  induction is with
  | nil => rfl
  | cons i rest ih => simp [foldOps, hz, ih]

theorem foldOps_preserves (op : I → X → X) (P : X → Prop)
    (hp : ∀ i x, P x → P (op i x)) (is : List I) (x : X) (hx : P x) :
    P (foldOps op is x) := by
  induction is generalizing x with
  | nil => exact hx
  | cons i rest ih => exact ih (op i x) (hp i x hx)

theorem foldOps_zero_member
    (op : I → X → X) (z : X) (hz : ∀ i, op i z = z)
    (i : I) (hc : ∀ j x, op i (op j x) = op j (op i x))
    (is : List I) (x : X) (hm : i ∈ is) (hx : op i x = z) :
    foldOps op is x = z := by
  induction is generalizing x with
  | nil => simp at hm
  | cons j rest ih =>
    rcases List.mem_cons.mp hm with hj | ht
    · subst j
      rw [foldOps, hx, foldOps_fixed op z hz]
    · exact ih (op j x) ht (by rw [hc, hx, hz])

end Bob
