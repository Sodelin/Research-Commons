import Init
set_option autoImplicit false
namespace SwapFromProductSquareCore0428
variable {A : Type} (mul : A → A → A)
local infixl:70 " ⋆ " => mul

/-- If both generators square to the same involution, the square of
    their product records precisely whether swapping incurs that sign.
    No scalar arithmetic, cancellation or globally central-sign axiom. -/
theorem productSquareIff (e s i j : A)
    (a : ∀ x y z : A, (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z))
    (l : ∀ x : A, e ⋆ x = x) (r : ∀ x : A, x ⋆ e = x)
    (ss : s ⋆ s = e) (ii : i ⋆ i = s) (jj : j ⋆ j = s) :
    (i ⋆ j) ⋆ (i ⋆ j) = s ↔ j ⋆ i = s ⋆ (i ⋆ j) := by
  have ci : i ⋆ s = s ⋆ i := by
    calc
      i ⋆ s = i ⋆ (i ⋆ i) := congrArg (mul i) ii.symm
      _ = (i ⋆ i) ⋆ i := (a i i i).symm
      _ = s ⋆ i := congrArg (fun t => t ⋆ i) ii
  have cj : j ⋆ s = s ⋆ j := by
    calc
      j ⋆ s = j ⋆ (j ⋆ j) := congrArg (mul j) jj.symm
      _ = (j ⋆ j) ⋆ j := (a j j j).symm
      _ = s ⋆ j := congrArg (fun t => t ⋆ j) jj
  constructor
  · intro H
    calc
      j ⋆ i = s ⋆ (s ⋆ (j ⋆ i)) := by rewrite [←a,ss,l]; rfl
      _ = s ⋆ (j ⋆ (i ⋆ s)) := by rewrite [ci,←a j s i,cj,a s j i]; rfl
      _ = i ⋆ ((i ⋆ j) ⋆ (i ⋆ j)) ⋆ j := by
        repeat' rewrite [a]
        rewrite [jj,←a i i _,ii]; rfl
      _ = s ⋆ (i ⋆ j) := by rewrite [H,ci,a]; rfl
  · intro H
    calc
      (i ⋆ j) ⋆ (i ⋆ j) = i ⋆ ((j ⋆ i) ⋆ j) := by
        repeat' rewrite [a]
        rfl
      _ = i ⋆ ((s ⋆ (i ⋆ j)) ⋆ j) := by rewrite [H]; rfl
      _ = s ⋆ ((i ⋆ i) ⋆ (j ⋆ j)) := by
        repeat' rewrite [a]
        rewrite [←a i s _,ci,a s i _]; rfl
      _ = s := by rewrite [ii,jj,ss,r]; rfl

theorem notCommuting (e s i j : A)
    (a : ∀ x y z : A, (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z))
    (ss : s ⋆ s = e) (ii : i ⋆ i = s) (jj : j ⋆ j = s)
    (distinct : s ≠ e) (p : (i ⋆ j) ⋆ (i ⋆ j) = s) : j ⋆ i ≠ i ⋆ j := by
  intro C
  apply distinct
  calc
    s = (i ⋆ j) ⋆ (i ⋆ j) := p.symm
    _ = i ⋆ ((j ⋆ i) ⋆ j) := by
      repeat' rewrite [a]
      rfl
    _ = (i ⋆ i) ⋆ (j ⋆ j) := by
      rewrite [C]
      repeat' rewrite [a]
      rfl
    _ = e := by rewrite [ii,jj,ss]; rfl

#print axioms productSquareIff
#print axioms notCommuting
end SwapFromProductSquareCore0428
