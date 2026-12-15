import PowerLive
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat}

private def inspectLayer (n k : Nat) (c : Store) : Cursor :=
  match fetch c (pack (clash n)) with
  | none => .live (k+1) c
  | some bs => .stopped k bs

private def expected (x : Claim n) (old : Store) :=
  stamp (grow (pack x) (old.map Prod.fst)) (updateS (fetch old) x)

/-- Chronological layer specification only. The actual audit does not
    construct this list. A failure consumes its own layer, then stops. -/
def demand : List (Claim n) → Cursor → List Store
  | _,.stopped _ _ => []
  | [],_ => []
  | x::xs,.live k old => expected x old :: demand xs (advance x (.live k old))

/-- A malformed or missing *required* layer fails. Any remaining layers
    are returned unchanged, not certified. -/
def audit : List (Claim n) → Cursor → List Store → Option (Cursor × List Store)
  | _,.stopped j bs,cs => some (.stopped j bs,cs)
  | [],s,cs => some (s,cs)
  | _::_,.live _ _,[] => none
  | x::xs,.live k old,c::cs =>
    if scan old x (grow (pack x) (old.map Prod.fst)) c
    then audit xs (inspectLayer n k c) cs else none

theorem audit_exact (xs : List (Claim n)) (s : Cursor) (cs : List Store)
    (t : Cursor) (rest : List Store) :
    audit xs s cs=some (t,rest) ↔ t=feed xs s ∧ cs=demand xs s ++ rest := by
  induction xs generalizing s cs with
  | nil =>
    cases s <;> constructor
    all_goals first
      | intro h;cases h;exact ⟨rfl,rfl⟩
      | rintro ⟨rfl,rfl⟩;rfl
  | cons x xs ih =>
    cases s with
    | stopped j bs =>
      constructor
      · intro h;cases h;exact ⟨rfl,rfl⟩
      rintro ⟨rfl,rfl⟩;rfl
    | live k old =>
      cases cs with
      | nil => exact ⟨fun h=>(nomatch h),fun h=>nomatch h.2⟩
      | cons c cs =>
        rw [audit,feed,demand,List.cons_append]
        split
        · next h =>
            have e : c=expected x old := (scan_exact ..).mp h
            subst c
            apply (ih _ _).trans
            exact ⟨fun p=>⟨p.1,congrArg (List.cons _) p.2⟩,fun p=>⟨p.1,(List.cons.inj p.2).2⟩⟩
        next h =>
          exact ⟨fun h=>(nomatch h),fun p=>False.elim (h ((scan_exact ..).mpr (List.cons.inj p.2).1))⟩

theorem audit_size (xs : List (Claim n)) (s : Cursor) :
    (feed xs s).processed = s.processed + (demand xs s).length := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases s with
    | stopped j bs => rfl
    | live k old =>
      rw [feed,demand,List.length_cons,ih]
      have e : (advance x (.live k old)).processed=k+1 := by
        rw [advance]
        split <;> rfl
      rw [e,Nat.succ_add]
      rfl

theorem audit_stitch (xs ys : List (Claim n)) (s : Cursor) (cs : List Store) :
    audit (xs++ys) s cs = (audit xs s cs).bind (fun p=>audit ys p.1 p.2) := by
  induction xs generalizing s cs with
  | nil => cases s <;> cases ys <;> rfl
  | cons x xs ih =>
    cases s with
    | stopped j bs => cases ys <;> rfl
    | live k old =>
      cases cs with
      | nil => rfl
      | cons c cs =>
        rw [List.cons_append,audit,audit]
        split
        · exact ih _ _
        rfl

theorem audit_witness (xs : List (Claim n)) (cs : List Store)
    (t : Cursor) (rest : List Store) (ok : audit xs (startLive n) cs=some (t,rest))
    (b : Binary xs.reverse) (j bs) (e : t.result=.failed j bs) :
    FirstAt xs.reverse j bs ∧ (demand xs (startLive n)).length=j+1 ∧
      cs=demand xs (startLive n) ++ rest := by
  obtain ⟨q,p⟩ := (audit_exact ..).mp ok
  subst t
  obtain ⟨a,u⟩ := live_failure xs b j bs e
  unfold runLive at u
  rw [audit_size] at u
  exact ⟨a,(Nat.zero_add _).symm.trans u,p⟩

#print axioms audit_exact
#print axioms audit_size
#print axioms audit_stitch
#print axioms audit_witness
private def demo (cs : List Store) :=
  (audit [ac,ab,bc,clash 3] (startLive 3) cs).map (fun p=>(p.1.result,p.2.length))
#eval demo [build [ac],build [ab,ac],build [bc,ab,ac],[]]
#eval demo [build [ac],build [ab,ac],[]]
#eval demo [build [ac],build [ab,ac]]
#eval (audit (n:=0) [] (startLive 0) [[]]).map (fun p=>(p.1.result,p.2.length))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

