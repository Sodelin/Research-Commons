import PowerPanelExport
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat}

private def choose (u v : Option (List Bool)) : Bool :=
  match u,v with
  | none,some _ => true
  | some a,some b => if weight a≤weight b+1 then false else true
  | _,_ => false

private def restore (t : Bool) (u v : Option (List Bool)) :=
  if t then v.map (true::·) else u.map (false::·)

private theorem restore_best (u v : Option (List Bool)) :
    restore (choose u v) u v=bestBranch u v := by
  cases u <;> cases v <;> first | rfl | skip
  rename_i a b
  change restore (if weight a≤weight b+1 then false else true) (some a) (some b)=
    (if weight a≤weight b+1 then some (false::a) else some (true::b))
  split <;> rfl

private def options (old : Store) (x : Claim n) (t : Line) :=
  (fetch old t,fetch old (plus (pack x) t))

def marks (old : Store) (x : Claim n) (ks : List Line) : List Bool :=
  ks.map (fun t=>choose (options old x t).1 (options old x t).2)

/-- Canonical keys are implicit. A tag is checked against the prior
    cache; on success one positional prefix bit reconstructs the cell. -/
def inflate (old : Store) (x : Claim n) : List Line → List Bool → Option Store
  | [],[] => some []
  | t::ts,d::ds =>
    if d=choose (options old x t).1 (options old x t).2 then
      (inflate old x ts ds).map (fun rs=>(t,restore d (options old x t).1 (options old x t).2)::rs)
    else none
  | _,_ => none

theorem inflate_exact (old : Store) (x : Claim n) (ks : List Line) (ds : List Bool) (c : Store) :
    inflate old x ks ds=some c ↔ ds=marks old x ks ∧ c=stamp ks (updateS (fetch old) x) := by
  induction ks generalizing ds c with
  | nil =>
    cases ds with
    | nil => exact ⟨fun e=>⟨rfl,(Option.some.inj e).symm⟩,fun p=>p.2.symm ▸ rfl⟩
    | cons _ _ => exact ⟨fun h=>(nomatch h),fun h=>nomatch h.1⟩
  | cons t ks ih =>
    cases ds with
    | nil => exact ⟨fun h=>(nomatch h),fun h=>nomatch h.1⟩
    | cons d ds =>
      rw [inflate]
      split
      · next e =>
        have g : restore d (options old x t).1 (options old x t).2=updateS (fetch old) x t := by
          rw [e,restore_best];rfl
        rw [g]
        constructor
        · intro h
          cases z : inflate old x ks ds with
          | none => rw [z] at h;contradiction
          | some l =>
            rw [z] at h
            have p := (ih ds l).mp z
            exact ⟨(congrArg (fun z=>z::ds) e).trans (congrArg (List.cons _) p.1),(Option.some.inj h).symm.trans (congrArg (List.cons _) p.2)⟩
        intro h
        obtain ⟨_,r⟩ := List.cons.inj h.1
        rw [(ih ds _).mpr ⟨r,rfl⟩,h.2]
        <;> rfl
      next e => exact ⟨fun h=>(nomatch h),fun h=>False.elim (e (List.cons.inj h.1).1)⟩

def layerTags (old : Store) (x : Claim n) := marks old x (grow (pack x) (old.map Prod.fst))

theorem tag_store (old : Store) (x : Claim n) (ds : List Bool) (c : Store) :
    inflate old x (grow (pack x) (old.map Prod.fst)) ds=some c ↔
      ds=layerTags old x ∧ scan old x (grow (pack x) (old.map Prod.fst)) c=true := by
  apply (inflate_exact ..).trans
  exact ⟨fun h=>⟨h.1,(scan_exact ..).mpr h.2⟩,fun h=>⟨h.1,(scan_exact ..).mp h.2⟩⟩

theorem tag_price (old : Store) (x : Claim n) :
    (layerTags old x).length=(stamp (grow (pack x) (old.map Prod.fst)) (updateS (fetch old) x)).length := by
  have len (ks : List Line) :
      (marks old x ks).length=(stamp ks (updateS (fetch old) x)).length := by
    induction ks with
    | nil => rfl
    | cons t ks ih => exact congrArg Nat.succ ih
  exact len _

#print axioms inflate_exact
#print axioms tag_store
#print axioms tag_price
private def demo (ds : List Bool) :=
  let o := build [ab]
  let ks := grow (pack ab) (o.map Prod.fst)
  ((layerTags o ab), (inflate o ab ks ds).map (fun s=>fetch s (pack ab)))
#eval demo [false,false]
#eval demo [true,false]
#eval demo []
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

