import PowerTagBill
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat}

private def slots (old : Store) (x : Claim n) (t : Line) :=
  (fetch old t,fetch old (plus (pack x) t))

private def winner (u v : Option (List Bool)) : Bool :=
  match u,v with
  | none,some _ => true
  | some a,some b => if weight a≤weight b+1 then false else true
  | _,_ => false

private theorem marksCons (old : Store) (x : Claim n) (t : Line) (ks : List Line) :
    marks old x (t::ks)=winner (fetch old t) (fetch old (plus (pack x) t)) :: marks old x ks := rfl

def squeezeTags (old : Store) (x : Claim n) : List Line → List Bool
  | [] => []
  | t::ts =>
    match slots old x t with
    | (some u,some v) => decide (weight v+1<weight u)::squeezeTags old x ts
    | _ => squeezeTags old x ts

private def decodeStep (next : List Bool → Option (List Bool))
    (uv : Option (List Bool) × Option (List Bool)) (ds : List Bool) :=
  match uv with
  | (some _,some _) => match ds with
    | [] => none
    | d::rest => (next rest).map (d::·)
  | (none,some _) => (next ds).map (true::·)
  | _ => (next ds).map (false::·)

def unsqueeze (old : Store) (x : Claim n) : List Line → List Bool → Option (List Bool)
  | [],ds => match ds with
    | [] => some []
    | _::_ => none
  | t::ts,ds => decodeStep (unsqueeze old x ts) (slots old x t) ds

def squeezeInflate (old : Store) (x : Claim n) (ks : List Line) (ds : List Bool) :=
  (unsqueeze old x ks ds).bind (inflate old x ks)

private theorem orderBit (u v : List Bool) :
    decide (weight v+1<weight u)=(if weight u≤weight v+1 then false else true) := by
  split
  · next h => exact decide_eq_false (Nat.not_lt_of_ge h)
  next h => exact decide_eq_true (Nat.lt_of_not_ge h)

-- The mapping between free branch bits and the full canonical tag vector.
theorem unsqueeze_exact (old : Store) (x : Claim n) (ks : List Line) (ds : List Bool) :
    unsqueeze old x ks ds=some (marks old x ks) ↔ ds=squeezeTags old x ks := by
  induction ks generalizing ds with
  | nil =>
    cases ds with
    | nil => exact ⟨fun _=>rfl,fun _=>rfl⟩
    | cons _ _ => exact ⟨fun h=>(nomatch h),fun h=>nomatch h⟩
  | cons t ks ih =>
    rw [squeezeTags,unsqueeze]
    unfold decodeStep
    unfold slots
    rw [marksCons]
    generalize e : fetch old t = u
    generalize f : fetch old (plus (pack x) t) = v
    have fixed (z : Bool) (ws : List Bool) :
        (Option.map (z::·) (unsqueeze old x ks ws)=some (z::marks old x ks)) ↔
          ws=squeezeTags old x ks := by
      constructor
      · intro h
        apply ih _ |>.mp
        cases hq : unsqueeze old x ks ws with
        | none => rw [hq] at h;contradiction
        | some v =>
          rw [hq] at h
          exact congrArg some ((List.cons.inj (Option.some.inj h)).2)
      intro h
      rw [(ih _).mpr h]
      rfl
    cases u <;> cases v
    · exact fixed false _
    · exact fixed true _
    · exact fixed false _
    rename_i u v
    cases ds with
    | nil => exact ⟨fun h=>(nomatch h),fun h=>nomatch h⟩
    | cons d ds =>
      change Option.map (d::·) (unsqueeze old x ks ds)=some (winner (some u) (some v)::marks old x ks) ↔
        d::ds=decide (weight v+1<weight u)::squeezeTags old x ks
      rw [orderBit]
      let w := if weight u≤weight v+1 then false else true
      change Option.map (d::·) (unsqueeze old x ks ds)=some (w::marks old x ks) ↔
        d::ds=w::squeezeTags old x ks
      constructor
      · intro h
        cases l : unsqueeze old x ks ds with
        | none => rw [l] at h;contradiction
        | some z =>
          rw [l] at h
          obtain ⟨e,f⟩ := List.cons.inj (Option.some.inj h)
          exact (congrArg (fun x=>x::ds) e).trans (congrArg (List.cons _) ((ih _).mp (l.trans (congrArg some f))))
      intro h
      obtain ⟨e,f⟩ := List.cons.inj h
      rw [e,(ih _).mpr f]
      rfl

theorem squeeze_exact (old : Store) (x : Claim n) (ks : List Line) (ds : List Bool) (c : Store) :
    squeezeInflate old x ks ds=some c ↔
      ds=squeezeTags old x ks ∧ c=stamp ks (updateS (fetch old) x) := by
  constructor
  · intro h
    unfold squeezeInflate at h
    cases e : unsqueeze old x ks ds with
    | none => rw [e] at h;contradiction
    | some z =>
      rw [e] at h
      have q := (inflate_exact old x ks z c).mp h
      exact ⟨(unsqueeze_exact ..).mp (e.trans (congrArg some q.1)),q.2⟩
  rintro ⟨h,e⟩
  unfold squeezeInflate
  rw [(unsqueeze_exact ..).mpr h]
  exact (inflate_exact ..).mpr ⟨rfl,e⟩

def contested (old : Store) (x : Claim n) : List Line → Nat
  | [] => 0
  | t::ts => match slots old x t with
    | (some _,some _) => contested old x ts+1
    | _ => contested old x ts

theorem squeeze_count (old : Store) (x : Claim n) (ks : List Line) :
    (squeezeTags old x ks).length=contested old x ks ∧ contested old x ks≤ks.length := by
  induction ks with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons t ks ih =>
    rw [squeezeTags,contested]
    cases slots old x t with
    | mk u v =>
      cases u <;> cases v
      · exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
      · exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
      · exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
      exact ⟨congrArg Nat.succ ih.1,Nat.succ_le_succ ih.2⟩

theorem all_forced (old : Store) (x : Claim n) (ks : List Line)
    (h : ∀ t,t∈ks → fetch old t=none ∨ fetch old (plus (pack x) t)=none) :
    squeezeTags old x ks=[] := by
  induction ks with
  | nil => rfl
  | cons t ks ih =>
    have q := ih (fun z m=>h z (.tail _ m))
    rw [squeezeTags]
    unfold slots
    cases h t (.head _) with
    | inl v => rw [v]; cases fetch old (plus (pack x) t) <;> exact q
    | inr v => rw [v]; cases fetch old t <;> exact q

#print axioms all_forced
private def demo (older : List (Claim 3)) (x : Claim 3) :=
  let old := build older
  let ks := grow (pack x) (old.map Prod.fst)
  let ds := squeezeTags old x ks
  (ks.length,ds,(squeezeInflate old x ks ds).isSome)
#eval demo [] ab
#eval demo [ab] ab
#eval demo [ab] bc
#print axioms unsqueeze_exact
#print axioms squeeze_exact
#print axioms squeeze_count
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

