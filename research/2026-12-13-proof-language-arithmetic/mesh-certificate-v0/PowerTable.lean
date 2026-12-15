import PowerPacked
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed
variable {n : Nat}

/-- Solver state contains no Claim and no Wiring. -/
def choose (i : Fin n) : List Line → Option Line
  | [] => none
  | r::rs => if hit i r then some r else choose i rs

def accepts (r : Line) (f : Row n) := decide (dot f n (Nat.le_refl _) r.bits=r.rhs)
def validate (rs : List Line) (f : Row n) := rs.all (fun r=>accepts r f)

def back (i : Fin n) (p : Line) : Option (Row n) → Option (Row n)
  | none => none
  | some f => if accepts p f then some f else some (flip f i)

def descend : (k : Nat) → k≤n → List Line → Option (Row n)
  | 0,_,rs => if validate rs (fun _ : Fin n=>false) then some (fun _=>false) else none
  | k+1,h,rs =>
    let i : Fin n := ⟨k,h⟩
    match choose i rs with
    | none => descend k (Nat.le_of_lt h) rs
    | some p => back i p (descend k (Nat.le_of_lt h) (sweep i p rs))

def runPacked (n : Nat) (rs : List Line) := descend n (Nat.le_refl _) rs

/-- The two outcomes carry the witness itself or refute every proposed row. -/
def Valid (ts : List (Claim n)) : Option (Row n) → Prop
  | none => ∀ f,¬Fits ts f
  | some f => Fits ts f

def Sized (m : Nat) : (k : Nat) → k≤n → List Line → Prop
  | 0,_,rs => cells rs=(n+1)*m
  | k+1,h,rs =>
    cells rs=(n+1)*m ∧
    match choose (⟨k,h⟩ : Fin n) rs with
    | none => Sized m k (Nat.le_of_lt h) rs
    | some p => Sized m k (Nat.le_of_lt h) (sweep (⟨k,h⟩ : Fin n) p rs)

theorem choose_ok (i : Fin n) (ts : List (Claim n)) (bin : Binary ts) :
    (choose i (ts.map pack)=none ∧ ∀ t,t∈ts → bitAt t i=false) ∨
    ∃ p,p∈ts ∧ bitAt p i=true ∧ choose i (ts.map pack)=some (pack p) := by
  induction ts with
  | nil => exact Or.inl ⟨rfl,fun _ h=>nomatch h⟩
  | cons t ts ih =>
    rw [List.map_cons,choose,hit_ok i t (bin _ (.head _))]
    cases e : bitAt t i
    · rcases ih (fun x h=>bin x (.tail _ h)) with ⟨a,b⟩|⟨p,h,g,r⟩
      · refine Or.inl ⟨a,?_⟩
        intro x u
        cases u with
        | head => exact e
        | tail _ v => exact b x v
      exact Or.inr ⟨p,.tail _ h,g,r⟩
    exact Or.inr ⟨t,.head _,e,rfl⟩

theorem validate_ok (ts : List (Claim n)) (bin : Binary ts) (f : Row n) :
    validate (ts.map pack) f=true ↔ Fits ts f := by
  apply Iff.trans _ (solution ts bin f)
  generalize ts.map pack=rs
  induction rs with
  | nil => exact ⟨fun _ _ t=>(nomatch t),fun _=>rfl⟩
  | cons t rs ih =>
    change (accepts t f && validate rs f)=true ↔ _
    constructor
    · intro h r m
      cases m with
      | head =>
        unfold Satisfied
        apply of_decide_eq_true
        change accepts t f=true
        cases e : accepts t f
        · rw [e] at h;contradiction
        rfl
      | tail _ g =>
        apply ih.mp _ _ g
        cases e : accepts t f <;> rw [e] at h
        · contradiction
        exact h
    intro h
    have u : accepts t f=true := decide_eq_true (show dot f n _ t.bits=t.rhs from h t (.head _))
    rw [u,ih.mpr (fun r l=>h r (.tail _ l))]
    rfl

theorem back_ok (ts : List (Claim n)) (bin : Binary ts) (p : Claim n) (mem : p∈ts)
    (i : Fin n) (a : bitAt p i=true) (q : Quiet (reduced ts p i) i.val)
    (res : Option (Row n)) (ok : Valid (reduced ts p i) res) :
    Valid ts (back i (pack p) res) := by
  cases res with
  | none =>
    exact fun f h=>ok f ((equivalence ts bin p mem i f (h p mem)).mpr h)
  | some f =>
    rw [back]
    by_cases e : accepts (pack p) f=true
    · rw [if_pos e]
      have t : Holds p f := by
        apply (pack_ok p (bin p mem) f).mp
        unfold Satisfied;exact of_decide_eq_true e
      exact (equivalence ts bin p mem i f t).mp ok
    rw [if_neg e]
    have bad : ¬Holds p f := by
      intro h
      apply e
      have r := (pack_ok p (bin p mem) f).mpr h
      unfold Satisfied at r
      exact decide_eq_true r
    apply (equivalence ts bin p mem i _ (repair p (bin p mem) f i a bad)).mp
    apply (all_ok ..).mp
    have z := (mask_ok ..).mpr (q i (Nat.le_refl _))
    rw [all_stable _ (flip f i) f _]
    · exact (all_ok ..).mpr ok
    intro j h
    exact if_neg (fun r : j=i=>by rw [r,z] at h;contradiction)
#print axioms choose_ok
#print axioms validate_ok
#print axioms back_ok

theorem descend_ok (k) (h : k≤n) (ts : List (Claim n)) (bin : Binary ts) (q : Quiet ts k) :
    Valid ts (descend k h (ts.map pack)) ∧ Sized ts.length k h (ts.map pack) := by
  induction k generalizing ts with
  | zero =>
    refine ⟨?_,exact_cells ts⟩
    rw [descend]
    by_cases a : validate (ts.map pack) (fun _ : Fin n=>false)=true
    · rw [if_pos a];exact (validate_ok ts bin _).mp a
    rw [if_neg a]
    intro f t
    apply a
    apply (validate_ok ts bin _).mpr
    apply (all_ok ..).mp
    rw [all_stable _ _ f _]
    · exact (all_ok ..).mpr t
    intro i g
    have u := (mask_ok ..).mpr (q i (Nat.zero_le _))
    rw [u] at g;contradiction
  | succ k ih =>
    let i : Fin n := ⟨k,h⟩
    rw [descend,Sized]
    rcases choose_ok i ts bin with ⟨e,m⟩|⟨p,mem,a,e⟩
    · have g := ih (Nat.le_of_lt h) ts bin (by
        intro j l
        by_cases r : j=i
        · rw [r];exact m
        exact q j (Nat.lt_of_le_of_ne l (fun e=>r (Fin.ext e.symm))))
      rw [e]
      exact ⟨g.1,exact_cells ts,g.2⟩
    obtain ⟨b,v⟩ := decrease ts bin p mem i a q
    obtain ⟨t,s⟩ := ih (Nat.le_of_lt h) (reduced ts p i) b v
    have len (xs : List (Claim n)) : (xs.map (clearAt p i)).length=xs.length := by
      induction xs with
      | nil => rfl
      | cons _ _ u => exact congrArg Nat.succ u
    rw [show (reduced ts p i).length=ts.length from len ts] at s
    rw [e]
    have r := sweep_ok ts bin p i
    rw [←r] at s t
    exact ⟨back_ok ts bin p mem i a v _ t,exact_cells ts,s⟩

theorem standalone (ts : List (Claim n)) (bin : Binary ts) :
    Valid ts (runPacked n (ts.map pack)) ∧
    Sized ts.length n (Nat.le_refl _) (ts.map pack) :=
  descend_ok n (Nat.le_refl _) ts bin (fun j h=>False.elim (Nat.not_lt_of_ge h j.isLt))

def verified (ts : List (Claim n)) (bin : Binary ts) : Certificate ts :=
  match h : runPacked n (ts.map pack) with
  | none => .conflict (by have v := (standalone ts bin).1;rw [h] at v;exact v)
  | some f => .witness f (by have v := (standalone ts bin).1;rw [h] at v;exact v)
#print axioms descend_ok
#print axioms standalone
#print axioms verified
#eval [[],[ab],[bc,ac],[ab,bc,ac]].map (fun ts=>
  (runPacked 3 (ts.map pack)).map (fun f=>tab f 3 (Nat.le_refl _)))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed
