import PowerReplay
import PowerShortest
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts : List (Claim n)} {x : Claim n} {cs : List Store}

/-- Newest row first. A positive alarm certifies a first failure;
    absence alone does not assert success (the receipt may be invalid). -/
def alarm (x : Claim n) (ts : List (Claim n)) (cs : List Store) : Option (List Bool) :=
  if replay ts cs then
    let old := fetch (baseOrHead n cs)
    match old (pack (clash n)) with
    | some _ => none
    | none => (old (pack (opposite x))).map (true::·)
  else none

private theorem toggle (x : Claim n) : plus (pack x) (pack (clash n))=pack (opposite x) := by
  have z (xs : List Bool) : xorList xs (List.replicate xs.length false)=xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.length_cons,List.replicate_succ,xorList,ih]
      cases a <;> rfl
  have q := z (pack x).bits
  rw [line_size] at q
  rw [clash_row,opposite_pack]
  dsimp only [plus]
  rw [q]
  cases (pack x).rhs <;> rfl

private theorem check_of (ts : List (Claim n)) (bs : List Bool)
    (l : bs.length=ts.length) (e : syndrome ts bs=pack (clash n)) :
    checkMask n (ts.map pack) bs=true := by
  have m (xs : List (Claim n)) : (xs.map pack).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  unfold syndrome at e
  unfold checkMask
  rw [m,l,decide_eq_true rfl,e,clash_row]
  dsimp only
  rw [decide_eq_true rfl]
  rfl

theorem lookup_clean (b : Binary ts) :
    lookupS ts (pack (clash n))=none ↔ ∃ f,Fits ts f := by
  apply (lookup_spec ..).1.trans
  constructor
  · intro no
    cases e : decideSource ts b with
    | inl f => exact ⟨f,(branches ts b).1 _ e⟩
    | inr bs =>
      have q := clash_derived _ bs.property
      exact False.elim (no _ q.1 q.2)
  rintro ⟨f,u⟩ bs l h
  exact check_sound ts b bs (check_of ts bs l h) f u

theorem alarm_spec (x : Claim n) (ts : List (Claim n)) (cs : List Store) (bs : List Bool) :
    alarm x ts cs=some bs ↔ replay ts cs=true ∧ lookupS ts (pack (clash n))=none ∧
      lookupS (x::ts) (pack (clash n))=some bs := by
  unfold alarm
  split
  next h =>
    dsimp only
    rw [replay_result ts cs h,replay_result ts cs h,update_exact ts x _ (line_size _)]
    unfold updateS
    rw [toggle]
    cases a : lookupS ts (pack (clash n)) with
    | some w => exact ⟨fun e=>(nomatch e),fun p=>nomatch p.2.1⟩
    | none =>
      cases lookupS ts (pack (opposite x)) <;> exact ⟨fun e=>⟨h,rfl,e⟩,fun p=>p.2.2⟩
  next h => exact ⟨fun e=>(nomatch e),fun p=>False.elim (h p.1)⟩

theorem first_failure (b : Binary (x::ts)) (cs : List Store) :
    (∃ bs,alarm x ts cs=some bs) ↔
    replay ts cs=true ∧ (∃ f,Fits ts f) ∧ ∀ f,¬Fits (x::ts) f := by
  have d : Binary ts := fun _ m=>b _ (.tail _ m)
  constructor
  · rintro ⟨bs,e⟩
    obtain ⟨v,z,t⟩ := (alarm_spec ..).mp e
    obtain ⟨l,h,_⟩ := (lookup_spec ..).2 _ t
    exact ⟨v,(lookup_clean d).mp z,check_sound _ b _ (check_of _ _ l h)⟩
  rintro ⟨v,p,no⟩
  cases a : lookupS (x::ts) (pack (clash n)) with
  | some bs => exact ⟨bs,(alarm_spec ..).mpr ⟨v,(lookup_clean d).mpr p,a⟩⟩
  | none =>
    obtain ⟨f,r⟩ := (lookup_clean b).mp a
    exact False.elim (no f r)

theorem alarm_witness (b : Binary (x::ts)) (bs : List Bool) (e : alarm x ts cs=some bs) :
    Shortest (x::ts) bs ∧ Circuit (picked (x::ts) bs) ∧
    (∀ k,OriginalBudget (x::ts) k ↔ weight bs≤k) ∧
    ∃ us,bs=true::us ∧ weight us≤n ∧ ProofOf ts (opposite x) us ∧
      ∀ vs,ProofOf ts (opposite x) vs → weight us≤weight vs := by
  obtain ⟨_,z,t⟩ := (alarm_spec ..).mp e
  obtain ⟨l,h,m⟩ := (lookup_spec ..).2 _ t
  have s : Shortest (x::ts) bs := ⟨check_of _ _ l h,fun vs a=>
    m vs (clash_derived _ a).1 (clash_derived _ a).2⟩
  obtain ⟨c,len,_⟩ := Shortest.circuit b bs s
  refine ⟨s,c,?_,?_⟩
  · intro k
    apply (support_exact _ b k).trans
    constructor
    · rintro ⟨vs,g,u⟩
      exact Nat.le_trans (s.2 _ g) u
    exact fun p=>⟨bs,s.1,p⟩
  rw [update_exact ts x _ (line_size _)] at t
  unfold updateS at t
  rw [z,toggle] at t
  cases a : lookupS ts (pack (opposite x)) with
  | none => rw [a] at t;contradiction
  | some us =>
    rw [a] at t
    have q : true::us=bs := Option.some.inj t
    rw [←q] at len
    obtain ⟨r,p,u⟩ := (lookup_spec ..).2 _ a
    exact ⟨us,q.symm,Nat.le_of_succ_le_succ len,⟨r,p⟩,fun vs y=>u vs y.1 y.2⟩

#print axioms lookup_clean
#print axioms alarm_spec
#print axioms first_failure
#print axioms alarm_witness
#eval alarm bc [ab,ac] (receipt [ab,ac])
#eval alarm bc [ab,ac] []
#eval alarm ab [ab,ac,bc] (receipt [ab,ac,bc])
#eval alarm ab [ab] (receipt [ab])
#eval alarm (clash 0) [] []
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

