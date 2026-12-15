import PowerTagDelta
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel
variable {n m : Nat}
variable (p : Fin m → Claim n) (a : Basis p m)

private def finish (n k : Nat) (c : Store) : Cursor :=
  match fetch c (pack (clash n)) with
  | none => .live (k+1) c
  | some bs => .stopped k bs

def encodeLayers : List (Claim n) → Cursor → List (List Bool)
  | _,.stopped _ _ => []
  | [],_ => []
  | x::xs,.live k old =>
    let t := projectClaim p a x
    layerTags old t :: encodeLayers xs (advance t (.live k old))

def validateLayers : List (Claim n) → Cursor → List (List Bool) →
    Option (Cursor × List (List Bool))
  | _,.stopped j bs,cs => some (.stopped j bs,cs)
  | [],s,cs => some (s,cs)
  | _::_,.live _ _,[] => none
  | x::xs,.live k old,ds::cs =>
    let t := projectClaim p a x
    (inflate old t (grow (pack t) (old.map Prod.fst)) ds).bind
      (fun c=>validateLayers xs (finish a.rank k c) cs)

theorem validate_exact (xs : List (Claim n)) (s u : Cursor) (cs tail : List (List Bool)) :
    validateLayers p a xs s cs=some (u,tail) ↔
      u=feedProjected p a xs s ∧ cs=encodeLayers p a xs s ++ tail := by
  induction xs generalizing s cs with
  | nil =>
    cases s <;> constructor
    all_goals first | intro h; cases h; exact ⟨rfl,rfl⟩ | rintro ⟨rfl,rfl⟩; rfl
  | cons x xs ih =>
    cases s with
    | stopped j bs =>
      constructor
      · intro h;cases h;exact ⟨rfl,rfl⟩
      rintro ⟨rfl,rfl⟩;rfl
    | live k old =>
      cases cs with
      | nil => exact ⟨fun h=>(nomatch h),fun h=>nomatch h.2⟩
      | cons ds cs =>
        rw [validateLayers,encodeLayers,feedProjected,List.cons_append]
        let t := projectClaim p a x
        let ks := grow (pack t) (old.map Prod.fst)
        let canonical := stamp ks (updateS (fetch old) t)
        change ((inflate old t ks ds).bind
          (fun c=>validateLayers p a xs (finish a.rank k c) cs)=some (u,tail)) ↔ _
        cases e : inflate old t ks ds with
        | none =>
          constructor
          · intro h;nomatch h
          intro h
          have q := (inflate_exact old t ks ds canonical).mpr ⟨(List.cons.inj h.2).1,rfl⟩
          exact False.elim (Option.noConfusion (e.symm.trans q))
        | some c =>
          obtain ⟨q,r⟩ := (inflate_exact old t ks ds c).mp e
          change validateLayers p a xs (finish a.rank k c) cs=some (u,tail) ↔ _
          rw [r]
          have eq : finish a.rank k canonical=advance t (.live k old) := rfl
          rw [eq]
          apply (ih _ _).trans
          exact ⟨fun h=>⟨h.1,(congrArg (fun z=>z::cs) q).trans (congrArg (List.cons _) h.2)⟩,
            fun h=>⟨h.1,(List.cons.inj h.2).2⟩⟩

theorem tags_length (xs : List (Claim n)) (s : Cursor) :
    (encodeLayers p a xs s).length=(emit p a xs s).length := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases s with
    | stopped _ _ => rfl
    | live _ _ => exact congrArg Nat.succ (ih _)

theorem tag_stream (b : BinaryPanel p) (xs : List (Claim n))
    (bin : Binary xs.reverse) (reads : Reads p xs.reverse) (tail : List (List Bool)) :
    let ds := encodeLayers p a xs (startLive a.rank)
    let s := runProjected p a xs
    validateLayers p a xs (startLive a.rank) (ds++tail)=some (s,tail) ∧
    s.result=(runLive xs).result ∧ ds.length=s.processed ∧
    ∀ j bs,s.result=.failed j bs → FirstAt xs.reverse j bs ∧ ds.length=j+1 := by
  dsimp only
  obtain ⟨e,w⟩ := stream_exact p a b xs bin reads
  have l := (tags_length p a xs _).trans (export_count p a xs)
  exact ⟨(validate_exact ..).mpr ⟨rfl,rfl⟩,e,l,fun j bs h=>⟨(w j bs h).1,l.trans (w j bs h).2⟩⟩

#print axioms validate_exact
#print axioms tags_length
#print axioms tag_stream
private def sample := basis examplePanel (by intro i;unfold examplePanel;split <;> rfl) 2 (Nat.le_refl _)
private def demo (xs : List (Claim 3)) :=
  let ds := encodeLayers examplePanel sample xs (startLive sample.rank)
  (ds,(validateLayers examplePanel sample xs (startLive sample.rank) (ds++[[]])).map (fun q=>(q.1.result,q.2.length)))
#eval demo [ab,bc,ac,clash 3]
#eval demo []
#eval (validateLayers examplePanel sample [ab] (startLive sample.rank) [[]]).isNone
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel

