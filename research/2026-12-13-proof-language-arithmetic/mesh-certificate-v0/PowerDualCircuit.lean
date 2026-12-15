import PowerDual
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts : List (Claim n)}

private theorem every {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p=true ↔ ∀ x,x∈xs → p x=true := by
  induction xs with
  | nil => exact ⟨fun _ _ h=>(nomatch h),fun _=>rfl⟩
  | cons x xs ih =>
    rw [List.all_cons]
    constructor
    · intro h y m
      have q : p x=true ∧ xs.all p=true := by
        cases a : p x <;> cases b : xs.all p <;> rw [a,b] at h <;> first | contradiction | exact ⟨rfl,rfl⟩
      cases m with
      | head => exact q.1
      | tail _ t => exact ih.mp q.2 _ t
    intro h
    rw [h _ (.head _),ih.mpr (fun y m=>h y (.tail _ m))]
    rfl

private theorem shift (u : List (Claim n)) a v :
    (u++[a])++v = u++a::v := by
  induction u with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

private theorem make (u v : List (Claim n)) (s : Separates (u++v)) :
    ∃ fs : List (Row n),fs.length=v.length ∧
      (∀ t,t∈u → ∀ f,f∈fs → answer t f=true) ∧ ∀ t,t∈v → spare t fs=true := by
  induction v generalizing u with
  | nil => exact ⟨[],rfl,fun _ _ _ m=>(nomatch m),fun _ m=>nomatch m⟩
  | cons a v ih =>
    obtain ⟨f,p,neg⟩ := s u a v rfl
    obtain ⟨fs,l,h,r⟩ := ih (u++[a]) (by rw [shift]; exact s)
    refine ⟨f::fs,congrArg Nat.succ l,?_,?_⟩
    · intro t m g z
      cases z with
      | head => exact (answer_ok ..).mpr (p t ((cat ..).mpr (.inl m)))
      | tail _ q => exact h t ((cat ..).mpr (.inl m)) g q
    intro t m
    cases m with
    | head =>
      have q := h a ((cat ..).mpr (.inr (.head _)))
      rw [spare,if_neg (show ¬answer a f=true from fun w=>neg ((answer_ok ..).mp w))]
      exact (every ..).mpr q
    | tail _ m =>
      rw [spare,if_pos ((answer_ok ..).mpr (p t ((cat ..).mpr (.inr m))))]
      exact r t m

theorem tight_circuit (b : Binary ts) :
    Circuit ts ↔ (∀ f,¬ Fits ts f) ∧
      ∃ fs : List (Row n),fs.length=ts.length ∧ disjointTests ts fs=true := by
  constructor
  · intro c
    obtain ⟨fs,l,_,r⟩ := make [] ts c.witness
    exact ⟨c.1,fs,l,(every ..).mpr r⟩
  rintro ⟨bad,fs,l,d⟩
  refine ⟨bad,?_⟩
  intro rs p q
  have bin : Binary rs := fun t m=>b t (p.subset m)
  cases e : decideSource rs bin with
  | inl f => exact ⟨f,(branches rs bin).1 _ e⟩
  | inr bs =>
    have k := dual_lower fs d _ ⟨rs,p,Nat.le_refl _,check_sound _ bin _ bs.property⟩
    rw [l] at k
    exact False.elim (Nat.not_le_of_lt q k)

#print axioms tight_circuit
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

