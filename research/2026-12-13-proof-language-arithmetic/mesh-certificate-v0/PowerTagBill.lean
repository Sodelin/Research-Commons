import PowerTagStream
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel
variable {n m : Nat}
variable (p : Fin m → Claim n) (a : Basis p m)

/-- Mathematical billing schedule, not a runtime algorithm used by validator.
    Prior rows are newest-first and already projected. -/
def acceptedRanks : List (Claim n) → List (Claim a.rank) → List Nat
  | [],_ => []
  | x::xs,older =>
    let nextRows := projectClaim p a x :: older
    augRank nextRows :: match lookupS nextRows (pack (clash a.rank)) with
    | none => acceptedRanks xs nextRows
    | some _ => []

theorem rank_bill_from (xs : List (Claim n)) (older : List (Claim a.rank)) (k : Nat) :
    (encodeLayers p a xs (.live k (build older))).map List.length =
      (acceptedRanks p a xs older).map (fun r=>2^r) := by
  induction xs generalizing older k with
  | nil => rfl
  | cons x xs ih =>
    let t := projectClaim p a x
    have e := (tag_price (build older) t).trans (rank_size (t::older))
    change ((layerTags (build older) t).length ::
      (encodeLayers p a xs (advance t (.live k (build older)))).map List.length) =
      ((2^augRank (t::older)) :: (match lookupS (t::older) (pack (clash a.rank)) with
      | none => acceptedRanks p a xs (t::older)
      | some _ => []).map (fun r=>2^r))
    rw [e]
    apply congrArg (List.cons _)
    have u : advance t (.live k (build older))=
        match fetch (build (t::older)) (pack (clash a.rank)) with
        | none => .live (k+1) (build (t::older))
        | some bs => .stopped k bs := rfl
    rw [u,build_exact]
    cases lookupS (t::older) (pack (clash a.rank)) with
    | none => exact ih _ _
    | some _ => cases xs <;> rfl

theorem rank_bill (xs : List (Claim n)) :
    (encodeLayers p a xs (startLive a.rank)).map List.length =
      (acceptedRanks p a xs []).map (fun r=>2^r) :=
  rank_bill_from p a xs [] 0

theorem rank_step (x : Claim a.rank) (older : List (Claim a.rank)) :
    (layerTags (build older) x).length=
      match fetch (build older) (pack x) with
      | none => (build older).length+(build older).length
      | some _ => (build older).length := by
  have h := (tag_price (build older) x).trans (rank_size (x::older))
  rw [augRank] at h
  rw [h,rank_size]
  cases fetch (build older) (pack x)
  · rw [Nat.pow_succ,Nat.mul_two]
  rfl

private theorem augMono (x : Claim a.rank) (older : List (Claim a.rank)) :
    augRank older≤augRank (x::older) := by
  rw [augRank]
  split
  · exact Nat.le_succ _
  exact Nat.le_refl _

theorem rank_monotone (xs : List (Claim n)) (older : List (Claim a.rank)) :
    (acceptedRanks p a xs older).Pairwise (·≤·) ∧
    ∀ r,r∈acceptedRanks p a xs older → augRank older≤r := by
  induction xs generalizing older with
  | nil => exact ⟨.nil,fun _ h=>nomatch h⟩
  | cons x xs ih =>
    let t := projectClaim p a x
    rw [acceptedRanks]
    change List.Pairwise (·≤·) (augRank (t::older) ::
      (match lookupS (t::older) (pack (clash a.rank)) with
       | none => acceptedRanks p a xs (t::older)
       | some _ => [])) ∧ _
    cases e : lookupS (t::older) (pack (clash a.rank)) with
    | some _ =>
      refine ⟨.cons (fun _ h=>nomatch h) .nil,?_⟩
      intro r h
      cases h with
      | head => exact augMono p a _ _
      | tail _ h => nomatch h
    | none =>
      obtain ⟨q,l⟩ := ih (t::older)
      refine ⟨.cons l q,?_⟩
      intro r h
      cases h with
      | head => exact augMono p a _ _
      | tail _ h => exact Nat.le_trans (augMono p a _ _) (l _ h)

#print axioms rank_bill_from
#print axioms rank_bill
#print axioms rank_step
#print axioms rank_monotone
private def sample := basis examplePanel (by intro i;unfold examplePanel;split <;> rfl) 2 (Nat.le_refl _)
#eval acceptedRanks examplePanel sample [ab,ab,bc,ac,clash 3] []
#eval (encodeLayers examplePanel sample [ab,ab,bc,ac,clash 3] (startLive sample.rank)).map List.length
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel

