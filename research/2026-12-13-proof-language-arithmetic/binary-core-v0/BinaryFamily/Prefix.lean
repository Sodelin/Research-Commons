import BinaryFamily.Body

namespace FreeProofAction

/-- Finite prefix order, defined only by splicing proof bodies. -/
def PrefixLE (u v : Body) : Prop := ∃ tail : Body, splice u tail=v

theorem prefix_refl (u : Body) : PrefixLE u u := ⟨.x,splice_zero_right u⟩

theorem zero_prefix (u : Body) : PrefixLE .x u := ⟨u,rfl⟩

theorem prefix_antisymm {a b : Body} (h : PrefixLE a b) (g : PrefixLE b a) : a=b := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := g
  cases t with
  | x => exact (splice_zero_right a).symm.trans ht
  | app t =>
    have hh : splice a (.app (splice t s))=a := by
      change splice a (splice (.app t) s)=a
      rw [← splice_assoc,ht]
      exact hs
    exact False.elim (no_proper_append a _ hh)

theorem prefix_app_right {a b : Body} (h : PrefixLE a b) : PrefixLE a (.app b) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨.app t,(splice_right_app a t).trans (congrArg Body.app ht)⟩

/-- A new head adds one and only one place to the earlier prefix scan. -/
theorem prefix_next_dichotomy (a b : Body) : PrefixLE a b ∨ PrefixLE (.app b) a := by
  rcases cut_compare a b with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact Or.inl ⟨k,(cut_iff_splice a b k).mp hk⟩
  · have h := (cut_iff_splice b a k).mp hk
    cases k with
    | x =>
      have e : b=a := (splice_zero_right b).symm.trans h
      exact Or.inl (e.symm ▸ prefix_refl a)
    | app k => exact Or.inr ⟨k,(splice_right_app b k).symm.trans h⟩

theorem prefix_zero_only {a : Body} (h : PrefixLE a .x) : a=.x :=
  prefix_antisymm h (zero_prefix _)

theorem prefix_trans_body {a b c : Body}
    (h : PrefixLE a b) (k : PrefixLE b c) : PrefixLE a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨splice u v,(splice_assoc a u v).symm.trans
    ((congrArg (fun t => splice t v) hu).trans hv)⟩

end FreeProofAction
