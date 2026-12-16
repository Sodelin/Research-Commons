import B9T5
namespace BlindB9T5
open Tree
inductive Tally : Tree → Prop where
| z : Tally e
| s {a} : Tally a → Tally (S a)
theorem collapse {x y} (hx : Tally x) (hy : Tally y) : ∃ u, Tally u ∧ J (P x y) u := by
  induction hy with
  | z => exact ⟨_,hx,J.r1 x⟩
  | @s a _ ih =>
    obtain ⟨u,h,p⟩ := ih
    exact ⟨_,.s h,.r4 (.r2 x a) (.r3 p)⟩
theorem normalize (x : Tree) : ∃ u, Tally u ∧ J x u := by
  induction x with
  | e => exact ⟨_,.z,.r5 _⟩
  | S _ ih =>
    obtain ⟨u,h,p⟩ := ih
    exact ⟨_,.s h,.r3 p⟩
  | P _ _ l r =>
    obtain ⟨u,h,p⟩ := l
    obtain ⟨v,k,q⟩ := r
    obtain ⟨w,f,s⟩ := collapse h k
    exact ⟨_,f,.r4 (.r7 p q) s⟩
theorem assoc (a b c : Tree) : J (P (P a b) c) (P a (P b c)) := by
  obtain ⟨u,h,p⟩ := normalize c
  refine .r4 (.r7 (.r5 _) p) (.r4 ?_ (.r6 (.r7 (.r5 _) (.r7 (.r5 _) p))))
  clear p
  induction h with
  | z => exact .r4 (.r1 _) (.r6 (.r7 (.r5 _) (.r1 _)))
  | s _ ih => exact .r4 (.r2 _ _) (.r4 (.r3 ih) (.r4 (.r6 (.r2 _ _)) (.r6 (.r7 (.r5 _) (.r2 _ _)))))
#check assoc
#print axioms assoc
end BlindB9T5
