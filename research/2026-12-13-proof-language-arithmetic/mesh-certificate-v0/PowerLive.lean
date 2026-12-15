import PowerFirst
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat}

/-- Runtime state between arrivals: one current store, or a terminal
    witness with zero-based failed arrival index (newest-first mask). -/
inductive Cursor where
  | live (seen : Nat) (cache : Store)
  | stopped (arrival : Nat) (mask : List Bool)

def Cursor.result : Cursor → Verdict
  | .live _ _ => .clean
  | .stopped j bs => .failed j bs

def Cursor.processed : Cursor → Nat
  | .live k _ => k
  | .stopped j _ => j+1

def startLive (n : Nat) : Cursor := .live 0 [(blank n,some [])]

def advance (x : Claim n) : Cursor → Cursor
  | .stopped j bs => .stopped j bs
  | .live k old =>
    let c := stamp (grow (pack x) (old.map Prod.fst)) (updateS (fetch old) x)
    match fetch c (pack (clash n)) with
    | none => .live (k+1) c
    | some bs => .stopped k bs

/-- Chronological input; terminal state returns without inspecting the rest. -/
def feed : List (Claim n) → Cursor → Cursor
  | _,.stopped j bs => .stopped j bs
  | [],s => s
  | x::xs,.live k old => feed xs (advance x (.live k old))

def runLive (arrivals : List (Claim n)) := feed arrivals (startLive n)

private def runBack : List (Claim n) → Cursor
  | [] => startLive n
  | x::ts => advance x (runBack ts)

private theorem layerCount (xs : List (Claim n)) : (receipt xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem next (x : Claim n) (ts : List (Claim n)) :
    diagnose (x::ts) (receipt (x::ts))=
    match diagnose ts (receipt ts) with
    | .clean =>
      match fetch (build (x::ts)) (pack (clash n)) with
      | none => .clean
      | some bs => .failed ts.length bs
    | r => r := by
  unfold diagnose
  rw [if_pos ((replay_exact ..).mpr rfl),if_pos ((replay_exact ..).mpr rfl),receipt]
  rw [←layerCount ts]
  rfl

private theorem invariant (ts : List (Claim n)) :
    (runBack ts).result=diagnose ts (receipt ts) ∧
    ∀ k c,runBack ts=.live k c → k=ts.length ∧ c=build ts := by
  induction ts with
  | nil => exact ⟨rfl,by intro k c e;cases e;exact ⟨rfl,rfl⟩⟩
  | cons x ts ih =>
    rw [runBack,next,←ih.1]
    cases e : runBack ts with
    | stopped j bs => exact ⟨rfl,fun _ _ t=>nomatch t⟩
    | live k old =>
      obtain ⟨l,v⟩ := ih.2 k old e
      subst k old
      rw [advance,build]
      split
      · exact ⟨rfl,by intro u c t;cases t;exact ⟨rfl,rfl⟩⟩
      · exact ⟨rfl,fun _ _ t=>nomatch t⟩

private theorem feed_eq (xs ys : List (Claim n)) :
    feed xs (runBack ys)=runBack (xs.reverseAux ys) := by
  induction xs generalizing ys with
  | nil => rw [List.reverseAux]; cases runBack ys <;> rfl
  | cons x xs ih =>
    rw [List.reverseAux,←ih,runBack]
    cases runBack ys <;> cases xs <;> rfl

theorem live_exact (xs : List (Claim n)) :
    (runLive xs).result=diagnose xs.reverse (receipt xs.reverse) := by
  change (feed xs (runBack [])).result=_
  rw [feed_eq]
  exact (invariant xs.reverse).1

theorem live_clean (xs : List (Claim n)) (b : Binary xs.reverse) :
    (runLive xs).result=.clean ↔ ∃ f,Fits xs.reverse f := by
  rw [live_exact]
  apply (clean_iff b _).trans
  exact ⟨And.right,fun p=>⟨(replay_exact ..).mpr rfl,p⟩⟩

theorem live_failure (xs : List (Claim n)) (b : Binary xs.reverse) (j bs)
    (e : (runLive xs).result=.failed j bs) :
    FirstAt xs.reverse j bs ∧ (runLive xs).processed=j+1 := by
  have t := e
  rw [live_exact] at t
  refine ⟨(failed_witness b _ _ t).2,?_⟩
  cases h : runLive xs <;> rw [h] at e
  · contradiction
  cases e
  rfl

theorem live_store (xs : List (Claim n)) (k c) (e : runLive xs=.live k c) :
    k=xs.reverse.length ∧ c=build xs.reverse ∧ c.length=2^augRank xs.reverse := by
  change feed xs (runBack [])=_ at e
  rw [feed_eq] at e
  obtain ⟨l,v⟩ := (invariant xs.reverse).2 _ _ e
  exact ⟨l,v,v.symm ▸ rank_size xs.reverse⟩

theorem halt_early (xs : List (Claim n)) (j bs) :
    feed xs (.stopped j bs)=.stopped j bs := by cases xs <;> rfl

#print axioms live_exact
#print axioms live_clean
#print axioms live_failure
#print axioms live_store
#print axioms halt_early
#eval ((runLive [ac,ab,bc,clash 3]).result,(runLive [ac,ab,bc,clash 3]).processed)
#eval ((runLive [ab,ab]).result,(runLive [ab,ab]).processed)
#eval ((runLive [clash 0,clash 0]).result,(runLive [clash 0,clash 0]).processed)
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

