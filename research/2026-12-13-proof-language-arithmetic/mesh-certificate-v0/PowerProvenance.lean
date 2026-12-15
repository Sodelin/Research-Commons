import PowerMask
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed
variable {n : Nat} {base rs : List Line} {r : Line}

structure Mark (n : Nat) (base : List Line) (r : Line) where
  code : List Bool
  len : code.length=base.length
  eq : sumMask n base code=r

inductive Tape (n : Nat) (base : List Line) : List Line → Type where
  | nil : Tape n base []
  | cons {r rs} (t : Mark n base r) (u : Tape n base rs) : Tape n base (r::rs)

def lift (a : Line) : {ys : List Line} → Tape n base ys → Tape n (a::base) ys
  | _,.nil => .nil
  | _,.cons t u => .cons ⟨false::t.code,congrArg Nat.succ t.len,t.eq⟩ (lift a u)

private theorem zeros (k : Nat) : (List.replicate k false).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.length_cons,ih]

private theorem first (w : r.bits.length=n) (xs : List Line) :
    sumMask n (r::xs) (true::List.replicate xs.length false)=r := by
  have z (ys : List Line) : sumMask n ys (List.replicate ys.length false)=blank n := by
    induction ys with
    | nil => rfl
    | cons t ys ih => rw [List.length_cons,List.replicate_succ];exact ih
  have q (ys : List Bool) : xorList ys (List.replicate ys.length false)=ys := by
    induction ys with
    | nil => rfl
    | cons b ys ih => rw [List.length_cons,List.replicate_succ,xorList,ih];cases b <;> rfl
  change plus r (sumMask n xs _)=r
  rw [z]
  unfold plus blank
  dsimp only
  rw [←w,q]
  cases r with
  | mk a b => cases b <;> rfl

def seed (n : Nat) : (xs : List Line) → Wide n xs → Tape n xs xs
  | [],_ => .nil
  | a::xs,w =>
    .cons ⟨true::List.replicate xs.length false,congrArg Nat.succ (zeros _),first (w a (.head _)) xs⟩
      (lift a (seed n xs (fun t m=>w t (.tail _ m))))

def picked (i : Fin n) {p : Line} : {ys : List Line} → Tape n base ys → choose i ys=some p → Mark n base p
  | _,.nil,h => nomatch h
  | _,.cons (r:=r) t u,h =>
    if e : hit i r=true then
      have a : r=p := Option.some.inj (by rw [choose,if_pos e] at h;exact h)
      a ▸ t
    else picked i u (by rw [choose,if_neg e] at h;exact h)

def carry (i : Fin n) (w : Wide n base) {p : Line} (v : Mark n base p) :
    {ys : List Line} → Tape n base ys → Tape n base (sweep i p ys)
  | _,.nil => .nil
  | _,.cons (r:=r) t u =>
    let a : Mark n base (if hit i r then plus r p else r) :=
      if e : hit i r=true then
        have g := linear base w t.code v.code t.len v.len
        ⟨xorList t.code v.code,g.1,by rw [g.2,t.eq,v.eq,if_pos e]⟩
      else ⟨t.code,t.len,by rw [t.eq,if_neg e]⟩
    .cons a (carry i w v u)
#print axioms seed
#print axioms picked
#print axioms carry

def QuietData (n : Nat) (k : Nat) (rs : List Line) :=
  ∃ ts : List (Claim n),Binary ts ∧ Quiet ts k ∧ ts.map pack=rs

private theorem all_zero (h : QuietData n 0 rs) : ∀ r,r∈rs → r.bits=List.replicate n false := by
  obtain ⟨ts,b,q,rfl⟩ := h
  have g (t : Claim n) (m : t∈ts) (i : Fin n) : coeff t i=false := by
    have z := (hit_ok i t (b _ m)).trans (q i (Nat.zero_le _) t m)
    have a (k) (l : k≤n) (lt : i.val<k) :
        getBit i.val k (tab (coeff t) k l)=coeff t i := by
      induction k with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ k ih =>
        rw [tab,getBit]
        split
        next e => rw [show (⟨k,l⟩ : Fin n)=i from Fin.ext e.symm]
        next e => exact ih _ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e)
    exact (a n _ i.isLt).symm.trans z
  have one (t : Claim n) (m : t∈ts) (k) (l : k≤n) :
      tab (coeff t) k l=List.replicate k false := by
    induction k with
    | zero => rfl
    | succ k ih => rw [tab,g _ m,ih,List.replicate_succ]
  have u (xs : List (Claim n)) (sub : ∀ t,t∈xs → t∈ts) :
      ∀ r,r∈xs.map pack → r.bits=List.replicate n false := by
    induction xs with
    | nil => intro _ h;contradiction
    | cons t xs ih =>
      intro r h
      cases h with
      | head => exact one t (sub t (.head _)) n _
      | tail _ l => exact ih (fun v m=>sub v (.tail _ m)) _ l
  exact u ts (fun _ h=>h)

abbrev ProofMask (n : Nat) (base : List Line) := {bs : List Bool // checkMask n base bs=true}

def finish : {ys : List Line} → Tape n base ys →
    (∀ r,r∈ys → r.bits=List.replicate n false) →
    (¬validate ys (fun _ : Fin n=>false)=true) → ProofMask n base
  | _,.nil,_,bad => False.elim (bad rfl)
  | _,.cons (r:=r) t u,q,bad =>
    if h : r.rhs=true then
      ⟨t.code,by
        unfold checkMask
        rw [t.eq,decide_eq_true t.len,h,decide_eq_true (q r (.head _))]
        rfl⟩
    else finish u (fun a m=>q a (.tail _ m)) (by
      intro g
      apply bad
      have z (k) (l : k≤n) : dot (fun _ : Fin n=>false) k l (List.replicate k false)=false := by
        induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ,dot,ih];rfl
      have e : accepts r (fun _ : Fin n=>false)=true := by
        unfold accepts
        apply decide_eq_true
        rw [q r (.head _),z,Bool.eq_false_iff.mpr h]
      change (accepts r (fun _ : Fin n=>false) && validate _ _)=true
      rw [e];exact g)
#print axioms finish

private theorem skip (i : Fin n) (q : QuietData n (i.val+1) rs) (e : choose i rs=none) :
    QuietData n i.val rs := by
  obtain ⟨ts,b,u,rfl⟩ := q
  rcases choose_ok i ts b with ⟨_,m⟩|⟨p,_,_,g⟩
  · refine ⟨ts,b,?_,rfl⟩
    intro j h
    by_cases r : j=i
    · rw [r];exact m
    exact u j (Nat.lt_of_le_of_ne h (fun t=>r (Fin.ext t.symm)))
  rw [e] at g;contradiction

private theorem step (i : Fin n) (q : QuietData n (i.val+1) rs) (e : choose i rs=some r) :
    QuietData n i.val (sweep i r rs) := by
  obtain ⟨ts,b,u,rfl⟩ := q
  rcases choose_ok i ts b with ⟨g,_⟩|⟨p,m,a,g⟩
  · rw [e] at g;contradiction
  obtain ⟨v,t⟩ := decrease ts b p m i a u
  rw [Option.some.inj (e.symm.trans g),sweep_ok ts b]
  exact ⟨_,v,t,rfl⟩

def extract (w : Wide n base) :
    (k : Nat) → (h : k≤n) → (ys : List Line) → Tape n base ys →
    QuietData n k ys → descend k h ys=none → ProofMask n base
  | 0,_,ys,t,q,bad =>
    finish t (all_zero q) (by intro h;rw [descend,if_pos h] at bad;contradiction)
  | k+1,h,ys,t,q,bad =>
    let i : Fin n := ⟨k,h⟩
    match e : choose i ys with
    | none => extract w k (Nat.le_of_lt h) ys t (skip i q e) (by
        rw [descend,e] at bad;exact bad)
    | some p => extract w k (Nat.le_of_lt h) (sweep i p ys) (carry i w (picked i t e) t)
        (step i q e) (by
          rw [descend,e] at bad
          change back i p (descend k (Nat.le_of_lt h) (sweep i p ys))=none at bad
          cases g : descend k (Nat.le_of_lt h) (sweep i p ys)
          · rfl
          rw [g,back] at bad
          split at bad <;> contradiction)

def sourceMask (ts : List (Claim n)) (bin : Binary ts) (bad : ∀ f,¬Fits ts f) :
    ProofMask n (ts.map pack) :=
  have w : Wide n (ts.map pack) := by
    clear bin bad
    induction ts with
    | nil => intro _ h;contradiction
    | cons t ts ih =>
      intro r h
      cases h with
      | head => exact line_size _
      | tail _ m => exact ih r m
  extract w n (Nat.le_refl _) _ (seed n _ w)
    ⟨ts,bin,fun i h=>False.elim (Nat.not_lt_of_ge h i.isLt),rfl⟩ (by
      have v := (standalone ts bin).1
      change runPacked n (ts.map pack)=none
      cases e : runPacked n (ts.map pack)
      · rfl
      next f => rw [e] at v;exact False.elim (bad f v))

theorem iff_mask (ts : List (Claim n)) (bin : Binary ts) :
    (∀ f,¬Fits ts f) ↔ ∃ bs,checkMask n (ts.map pack) bs=true := by
  constructor
  · intro bad
    exact ⟨(sourceMask ts bin bad).val,(sourceMask ts bin bad).property⟩
  exact fun ⟨_,h⟩=>check_sound ts bin _ h
def explain (ts : List (Claim n)) (bin : Binary ts) :
    Sum (Row n) (ProofMask n (ts.map pack)) :=
  match verified ts bin with
  | .witness f _ => .inl f
  | .conflict bad => .inr (sourceMask ts bin bad)
#print axioms explain
#print axioms extract
#print axioms sourceMask
#print axioms iff_mask
private theorem cycleBinary : Binary [ab,bc,ac] := by
  intro t h
  cases h with
  | head => rfl
  | tail _ h =>
    cases h with
    | head => rfl
    | tail _ h =>
      cases h with
      | head => rfl
      | tail _ h => contradiction

#eval (sourceMask [ab,bc,ac] cycleBinary cycle_conflict).val
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed
