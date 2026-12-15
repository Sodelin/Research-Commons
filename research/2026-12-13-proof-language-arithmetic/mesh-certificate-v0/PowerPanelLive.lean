import PowerPanelMask
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel
variable {n m : Nat}

private theorem mapLen {α β : Type} (q : α → β) (xs : List α) :
    (xs.map q).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ e => exact congrArg Nat.succ e

/-- Identical Boolean leaves on the exact positional mask tree imply
    identical winning masks, even in the presence of ties. -/
theorem same_winner (xs : List (Claim n)) (q : Claim n → Claim m)
    (u v : Line → Bool) (h : ∀ bs : List Bool,bs.length=xs.length →
      u (syndrome xs bs)=v (syndrome (xs.map q) bs)) :
    (cheapestMask xs u).result=(cheapestMask (xs.map q) v).result := by
  induction xs generalizing u v with
  | nil =>
    have e : u (blank n)=v (blank m) := h [] rfl
    rw [List.map_nil,cheapestMask,cheapestMask]
    split <;> split <;> first | rfl | (exfalso; solve | apply_assumption; rw [e]; assumption | apply_assumption; rw [←e]; assumption)
  | cons x xs ih =>
    rw [List.map_cons,branch_eq,branch_eq,ih u v (fun bs l=>h (false::bs) (congrArg Nat.succ l))]
    apply congrArg (bestBranch _)
    exact ih _ _ (fun bs l=>h (true::bs) (congrArg Nat.succ l))

private theorem leaf (xs : List (Claim n)) (bs : List Bool) (l : bs.length=xs.length) :
    sameLine (syndrome xs bs) (pack (clash n))=checkMask n (xs.map pack) bs := by
  unfold sameLine checkMask syndrome
  rw [mapLen,l,decide_eq_true rfl,clash_row]
  dsimp only
  cases (sumMask n (xs.map pack) bs).rhs <;>
    cases decide ((sumMask n (xs.map pack) bs).bits=List.replicate n false) <;> rfl

variable (p : Fin m → Claim n) (a : Basis p m)
theorem project_winner (b : BinaryPanel p) (xs : List (Claim n))
    (bin : Binary xs) (reads : Reads p xs) :
    lookupS xs (pack (clash n))=lookupS (xs.map (projectClaim p a)) (pack (clash a.rank)) := by
  apply same_winner
  intro bs l
  exact (leaf xs bs l).trans ((project_mask p a b xs bin reads bs).trans
    (leaf _ bs (l.trans (mapLen _ xs).symm)).symm)

-- Honest receipt recurrence from PowerLive is used only in the proof.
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

private theorem back (b : BinaryPanel p) (xs : List (Claim n))
    (bin : Binary xs) (reads : Reads p xs) :
    diagnose xs (receipt xs)=diagnose (xs.map (projectClaim p a)) (receipt (xs.map (projectClaim p a))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := project_winner p a b (x::xs) bin reads
    rw [List.map_cons] at e
    rw [List.map_cons,next,next,build_exact,build_exact,e,mapLen,
      ih (fun t h=>bin t (.tail _ h)) (fun t h=>reads t (.tail _ h))]

private theorem rev {α β : Type} (q : α → β) (xs ys : List α) :
    (xs.map q).reverseAux (ys.map q)=(xs.reverseAux ys).map q := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => exact ih (x::ys)

theorem project_live (b : BinaryPanel p) (xs : List (Claim n))
    (bin : Binary xs.reverse) (reads : Reads p xs.reverse) :
    (runLive xs).result=(runLive (xs.map (projectClaim p a))).result := by
  have e : (xs.map (projectClaim p a)).reverse=xs.reverse.map (projectClaim p a) := rev _ xs []
  rw [live_exact,live_exact,e]
  exact back p a b _ bin reads

theorem project_first (b : BinaryPanel p) (xs : List (Claim n))
    (bin : Binary xs.reverse) (reads : Reads p xs.reverse)
    (j : Nat) (bs : List Bool)
    (h : (runLive (xs.map (projectClaim p a))).result=.failed j bs) :
    FirstAt xs.reverse j bs ∧ (runLive (xs.map (projectClaim p a))).processed=j+1 := by
  refine ⟨(live_failure xs bin j bs ((project_live p a b xs bin reads).trans h)).1,?_⟩
  cases e : runLive (xs.map (projectClaim p a)) <;> rw [e] at h
  · contradiction
  cases h
  rfl

/-- Project rows on demand; do not map the whole input before scanning. -/
def feedProjected : List (Claim n) → Cursor → Cursor
  | _,.stopped j bs => .stopped j bs
  | [],s => s
  | x::xs,.live k old =>
    feedProjected xs (advance (projectClaim p a x) (.live k old))

def runProjected (xs : List (Claim n)) := feedProjected p a xs (startLive a.rank)

theorem on_demand (xs : List (Claim n)) (s : Cursor) :
    feedProjected p a xs s=feed (xs.map (projectClaim p a)) s := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases s with
    | stopped _ _ => rfl
    | live _ _ => exact ih _

theorem stream_exact (b : BinaryPanel p) (xs : List (Claim n))
    (bin : Binary xs.reverse) (reads : Reads p xs.reverse) :
    (runProjected p a xs).result=(runLive xs).result ∧
      ∀ j bs,(runProjected p a xs).result=.failed j bs →
        FirstAt xs.reverse j bs ∧ (runProjected p a xs).processed=j+1 := by
  have e : runProjected p a xs=runLive (xs.map (projectClaim p a)) := on_demand p a xs _
  rw [e]
  exact ⟨(project_live p a b xs bin reads).symm,project_first p a b xs bin reads⟩

#print axioms on_demand
#print axioms stream_exact
#print axioms same_winner
#print axioms project_winner
#print axioms project_live
#print axioms project_first
private def sample := basis examplePanel (by intro i;unfold examplePanel;split <;> rfl) 2 (Nat.le_refl _)
private def demo (xs : List (Claim 3)) :=
  ((runLive xs).result,(runProjected examplePanel sample xs).result)
#eval demo []
#eval demo [ab,bc,ab]
#eval demo [ab,bc,ab,ac,clash 3]
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel

