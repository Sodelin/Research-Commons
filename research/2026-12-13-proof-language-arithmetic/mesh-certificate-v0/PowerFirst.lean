import PowerAlarm
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts : List (Claim n)} {cs : List Store}

/-- Newest occurrence first. A failure index counts strictly older rows,
    starting at zero. Its mask addresses only the failing arrival prefix,
    also newest first, so later arrivals never change the answer. -/
inductive Verdict where
  | invalid
  | clean
  | failed (arrival : Nat) (mask : List Bool)
deriving Repr

private def oldest (n : Nat) : List Store → Verdict
  | [] => .clean
  | c::cs =>
    match oldest n cs with
    | .clean =>
      match fetch c (pack (clash n)) with
      | none => .clean
      | some bs => .failed cs.length bs
    | r => r

def diagnose (ts : List (Claim n)) (cs : List Store) :=
  if replay ts cs then oldest n cs else .invalid

def FirstAt (ts : List (Claim n)) (j : Nat) (bs : List Bool) :=
  ∃ later x older,ts=later++(x::older) ∧ older.length=j ∧ (∃ f,Fits older f) ∧
    (∀ f,¬Fits (x::older) f) ∧ Shortest (x::older) bs ∧ Circuit (picked (x::older) bs) ∧
    (∀ k,OriginalBudget (x::older) k ↔ weight bs≤k) ∧
    ∃ us,bs=true::us ∧ weight us≤n ∧ ProofOf older (opposite x) us ∧
      ∀ vs,ProofOf older (opposite x) vs → weight us≤weight vs

private def ValidFirst (ts : List (Claim n)) : Verdict → Prop
  | .invalid => False
  | .clean => ∃ f,Fits ts f
  | .failed j bs => FirstAt ts j bs

private theorem layerCount (xs : List (Claim n)) : (receipt xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem valid (b : Binary ts) : ValidFirst ts (oldest n (receipt ts)) := by
  induction ts with
  | nil => exact ⟨fun _=>false,fun _ m=>nomatch m⟩
  | cons x ts ih =>
    have d : Binary ts := fun _ m=>b _ (.tail _ m)
    have v := ih d
    rw [receipt,oldest]
    cases r : oldest n (receipt ts) with
    | invalid => rw [r] at v; exact False.elim v
    | failed j bs =>
      rw [r] at v
      change FirstAt ts j bs at v
      obtain ⟨later,y,older,e,t⟩ := v
      exact ⟨x::later,y,older,congrArg (List.cons x) e,t⟩
    | clean =>
      rw [r] at v
      change ∃ f,Fits ts f at v
      dsimp only
      rw [build_exact,layerCount]
      cases h : lookupS (x::ts) (pack (clash n)) with
      | none => exact (lookup_clean b).mp h
      | some bs =>
        have a : alarm x ts (receipt ts)=some bs :=
          (alarm_spec ..).mpr ⟨(replay_exact ..).mpr rfl,(lookup_clean d).mpr v,h⟩
        have no := ((first_failure b _).mp ⟨bs,a⟩).2.2
        exact ⟨[],x,ts,rfl,rfl,v,no,alarm_witness b bs a⟩

theorem invalid_iff (b : Binary ts) (cs : List Store) :
    diagnose ts cs=.invalid ↔ replay ts cs=false := by
  unfold diagnose
  split
  next h =>
    have v := valid b
    rw [←(replay_exact ..).mp h] at v
    exact ⟨fun e=>False.elim (by rw [e] at v;exact v),
      fun p=>False.elim (Bool.false_ne_true (p.symm.trans h))⟩
  next h =>
    cases e : replay ts cs with
    | false => exact ⟨fun _=>rfl,fun _=>rfl⟩
    | true => exact False.elim (h e)

theorem failed_witness (b : Binary ts) (j : Nat) (bs : List Bool)
    (h : diagnose ts cs=.failed j bs) : replay ts cs=true ∧ FirstAt ts j bs := by
  unfold diagnose at h
  split at h
  next p =>
    have v := valid b
    rw [←(replay_exact ..).mp p,h] at v
    exact ⟨p,v⟩
  contradiction

private theorem noFit {j bs} (w : FirstAt ts j bs) : ∀ f,¬Fits ts f := by
  obtain ⟨later,x,older,e,_,_,no,_⟩ := w
  subst ts
  exact fun f h=>no f (fun a m=>h a ((cat ..).mpr (.inr m)))

theorem clean_iff (b : Binary ts) (cs : List Store) :
    diagnose ts cs=.clean ↔ replay ts cs=true ∧ ∃ f,Fits ts f := by
  unfold diagnose
  split
  next p =>
    have v := valid b
    rw [←(replay_exact ..).mp p] at v
    constructor
    · intro e
      rw [e] at v
      exact ⟨p,v⟩
    rintro ⟨_,f,g⟩
    cases e : oldest n cs with
    | invalid => rw [e] at v;exact False.elim v
    | clean => rfl
    | failed j bs => rw [e] at v;exact False.elim (noFit (j:=j) (bs:=bs) v f g)
  next h => exact ⟨fun e=>(nomatch e),fun p=>False.elim (h p.1)⟩

theorem failure_iff (b : Binary ts) (cs : List Store) :
    (∃ j bs,diagnose ts cs=.failed j bs) ↔ replay ts cs=true ∧ ∀ f,¬Fits ts f := by
  constructor
  · rintro ⟨j,bs,h⟩
    obtain ⟨p,w⟩ := failed_witness b j bs h
    exact ⟨p,noFit w⟩
  rintro ⟨p,no⟩
  cases e : diagnose ts cs with
  | invalid => exact False.elim (Bool.false_ne_true (((invalid_iff b cs).mp e).symm.trans p))
  | clean =>
    obtain ⟨f,g⟩ := ((clean_iff b cs).mp e).2
    exact False.elim (no f g)
  | failed j bs => exact ⟨j,bs,rfl⟩

#print axioms invalid_iff
#print axioms failed_witness
#print axioms clean_iff
#print axioms failure_iff
#eval diagnose [clash 3,bc,ab,ac] (receipt [clash 3,bc,ab,ac])
#eval diagnose [clash 3,bc,ab,ac] (receipt [bc,ab,ac])
#eval diagnose [ab,ab] (receipt [ab,ab])
#eval diagnose [clash 0] (receipt [clash 0])
#eval diagnose ([] : List (Claim 0)) []
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

