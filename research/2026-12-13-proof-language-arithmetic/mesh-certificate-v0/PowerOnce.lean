import PowerProvenance
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {base rs : List Line} {r : Line}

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


/-- Payload only. Projection to the old solver occurs solely in proof fields. -/
abbrev Payload (n : Nat) (base : List Line) := Sum (Row n) (ProofMask n base)
def forget : Payload n base → Option (Row n)
  | .inl f => some f
  | .inr _ => none

def unwind (i : Fin n) (p : Line) : Payload n base → Payload n base
  | .inl f => .inl (if accepts p f then f else flip f i)
  | .inr m => .inr m

theorem unwind_ok (i : Fin n) (p : Line) (a : Payload n base) :
    forget (unwind i p a)=back i p (forget a) := by
  cases a with
  | inr m => rfl
  | inl f => rw [unwind,forget,forget,back];split <;> rfl

def solveWith (w : Wide n base) :
    (k : Nat) → (h : k≤n) → (ys : List Line) → Tape n base ys →
    QuietData n k ys → {a : Payload n base // forget a=descend k h ys}
  | 0,_,ys,t,q =>
    if e : validate ys (fun _ : Fin n=>false)=true then
      ⟨.inl (fun _=>false),by rw [descend,if_pos e];rfl⟩
    else
      ⟨.inr (finish t (all_zero q) e),by rw [descend,if_neg e];rfl⟩
  | k+1,h,ys,t,q =>
    let i : Fin n := ⟨k,h⟩
    match e : choose i ys with
    | none =>
      let a := solveWith w k (Nat.le_of_lt h) ys t (skip i q e)
      ⟨a.val,by rw [descend,e];exact a.property⟩
    | some p =>
      let a := solveWith w k (Nat.le_of_lt h) (sweep i p ys) (carry i w (picked i t e) t)
        (step i q e)
      ⟨unwind i p a.val,by rw [unwind_ok,a.property,descend,e]⟩

theorem wide (ts : List (Claim n)) : Wide n (ts.map pack) := by
  induction ts with
  | nil => intro _ h;contradiction
  | cons t ts ih =>
    intro r h
    cases h with
    | head => exact line_size _
    | tail _ m => exact ih r m

def decidePacked (n : Nat) (rs : List Line) (w : Wide n rs) (q : QuietData n n rs) :=
  solveWith w n (Nat.le_refl _) rs (seed n _ w) q

def decideSource (ts : List (Claim n)) (bin : Binary ts) : Payload n (ts.map pack) :=
  (decidePacked n (ts.map pack) (wide ts)
    ⟨ts,bin,fun i h=>False.elim (Nat.not_lt_of_ge h i.isLt),rfl⟩).val

theorem project_ok (ts : List (Claim n)) (bin : Binary ts) :
    forget (decideSource ts bin)=runPacked n (ts.map pack) :=
  (decidePacked n (ts.map pack) (wide ts)
    ⟨ts,bin,fun i h=>False.elim (Nat.not_lt_of_ge h i.isLt),rfl⟩).property

theorem branches (ts : List (Claim n)) (bin : Binary ts) :
    (∀ f,decideSource ts bin=.inl f → Fits ts f) ∧
    (∀ b,decideSource ts bin=.inr b →
      checkMask n (ts.map pack) b.val=true ∧ b.val.length=ts.length ∧ ∀ f,¬Fits ts f) := by
  have z := (standalone ts bin).1
  rw [←project_ok ts bin] at z
  constructor
  · intro f e;rw [e] at z;exact z
  intro b _
  have l (xs : List (Claim n)) : (xs.map pack).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  exact ⟨b.property,(mask_length _ _ b.property).trans (l _),check_sound _ bin _ b.property⟩
#print axioms unwind_ok
#print axioms solveWith
#print axioms decidePacked
#print axioms project_ok
#print axioms branches

/-- Count only one active matrix and its associated masks; exclude all temporaries,
the original input, list structure, retained pivots and stack. -/
def codes : {ys : List Line} → Tape n base ys → Nat
  | _,.nil => 0
  | _,.cons t u => codes u + t.code.length

theorem codes_ok (t : Tape n base rs) : codes t=base.length*rs.length := by
  induction t with
  | nil => rfl
  | cons t u ih => rw [codes,ih,t.len,List.length_cons,Nat.mul_succ]

theorem payload (w : Wide n rs) (t : Tape n base rs) (l : rs.length=base.length) :
    cells rs+codes t=(n+1)*base.length+base.length*base.length := by
  have c (xs : List Line) (h : Wide n xs) : cells xs=(n+1)*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [cells,h a (.head _),ih (fun b m=>h b (.tail _ m)),List.length_cons,Nat.mul_succ]
  rw [c rs w,codes_ok,l]

theorem after_step {k : Nat} (w : Wide n base) (q : QuietData n k rs)
    (t : Tape n base rs) (l : rs.length=base.length) (i : Fin n) (e : choose i rs=some r) :
    cells (sweep i r rs)+codes (carry i w (picked i t e) t)=
      (n+1)*base.length+base.length*base.length := by
  apply payload
  · obtain ⟨ts,b,_,eq⟩ := q
    rw [←eq] at e ⊢
    rcases choose_ok i ts b with ⟨g,_⟩|⟨p,_,_,g⟩
    · rw [e] at g;contradiction
    rw [Option.some.inj (e.symm.trans g),sweep_ok ts b]
    exact wide _
  have len (xs : List Line) : (sweep i r xs).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  exact (len rs).trans l

theorem initial (ts : List (Claim n)) :
    cells (ts.map pack)+codes (seed n _ (wide ts))=(n+1)*ts.length+ts.length*ts.length := by
  have l (xs : List (Claim n)) : (xs.map pack).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  rw [exact_cells,codes_ok,l]
#print axioms codes_ok
#print axioms payload
#print axioms after_step
#print axioms initial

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


def showResult (ts : List (Claim n)) (bin : Binary ts) :=
  match decideSource ts bin with
  | .inl f => ("solution",tab f n (Nat.le_refl _))
  | .inr b => ("mask",b.val)
#eval (showResult [bc,ac] (fun t h=>cycleBinary t (.tail _ h)),showResult [ab,bc,ac] cycleBinary,
  showResult [ab,bc,ac,ab] (by
    intro t h
    cases h with
    | head => rfl
    | tail _ h =>
      cases h with
      | head => rfl
      | tail _ h =>
        cases h with
        | head => rfl
        | tail _ h =>
          cases h with
          | head => rfl
          | tail _ h => contradiction))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
