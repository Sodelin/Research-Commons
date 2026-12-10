import Bob.Modular

namespace Bob.Composition

universe u v w

theorem foldOps_append {I : Type u} {X : Type v}
    (op : I → X → X) (a b : List I) (x : X) :
    foldOps op (a ++ b) x = foldOps op b (foldOps op a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons i rest ih => exact ih (op i x)

theorem foldOps_intertwine {I : Type u} {X : Type v} {Y : Type w}
    (op : I → X → X) (op' : I → Y → Y)
    (F : X → Y) (hF : ∀ i x, F (op i x) = op' i (F x)) (a : List I) (x : X) :
    F (foldOps op a x) = foldOps op' a (F x) := by
  induction a generalizing x with
  | nil => rfl
  | cons i rest ih => simpa only [foldOps, hF] using ih (op i x)

theorem foldOps_perm {I : Type u} {X : Type v} (op : I → X → X)
    (hc : ∀ i j x, op i (op j x) = op j (op i x))
    {a b : List I} (hp : a.Perm b) (x : X) :
    foldOps op a x = foldOps op b x := by
  induction hp generalizing x with
  | nil => rfl
  | cons i hp ih => exact ih (op i x)
  | swap i j a => simp only [foldOps, hc i j x]
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

theorem modular_cover_grows
    (a b : List Int) (q : Int) (g : Int → Int)
    (hcover : ∃ h, h ∈ a ∧ q ∣ h) :
    Bob.Shifts.mixed (a ++ b) (Bob.Modular.probe q g) = (fun _ => 0) := by
  obtain ⟨h, hm, hd⟩ := hcover
  exact Bob.Modular.probe_zero _ q h g (List.mem_append_left b hm) hd

end Bob.Composition

#print axioms Bob.Composition.foldOps_append
#print axioms Bob.Composition.foldOps_intertwine
#print axioms Bob.Composition.foldOps_perm
#print axioms Bob.Composition.modular_cover_grows
