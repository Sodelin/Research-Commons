import PowerCertify
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity
variable {n : Nat}

private theorem odd (x : Nat) : 2 ∣ x+1 ↔ ¬(2 ∣ x) := by
  induction x with
  | zero =>
    have h : ¬(2 ∣ 1) := fun e=>Bool.false_ne_true ((check_ok 2 1).mpr e)
    exact ⟨fun t=>False.elim (h t),fun t=>False.elim (t ⟨0,rfl⟩)⟩
  | succ x ih =>
    have r : 2 ∣ x+2 ↔ 2 ∣ x :=
      (same_ok (d:=2) (by decide) (x+2) 0).symm.trans
        ((shift (d:=2) (a:=2) (b:=0) (by decide) ⟨0,by decide,1,0,rfl,rfl⟩ x 0).trans
          (same_ok (d:=2) (by decide) x 0))
    constructor
    · intro a b;exact ih.mp b (r.mp a)
    intro a
    by_cases h : check 2 x=true
    · exact r.mpr ((check_ok ..).mp h)
    exact False.elim (a (ih.mpr (fun e=>h ((check_ok ..).mpr e))))

private theorem toggle {x y : Nat} :
    Same 2 (x+1) y ↔ ¬Same 2 x y := by
  apply (same_ok (by decide) ..).trans
  rw [Nat.add_right_comm x 1]
  apply (odd _).trans
  exact ⟨fun a b=>a ((same_ok (by decide) ..).mp b),fun a b=>a ((same_ok (by decide) ..).mpr b)⟩

private theorem symm {a b : Nat} : Same 2 a b ↔ Same 2 b a := by
  constructor <;> rintro ⟨r,t,i,j,u,v⟩ <;> exact ⟨r,t,j,i,v,u⟩

private theorem paired {x y a b : Nat} (u : ¬Same 2 x y) (v : ¬Same 2 a b) :
    Same 2 (x+a) (y+b) := by
  have q := (shift (by decide) (symm.mp (toggle.mpr (fun h=>v (symm.mp h)))) (x+1) y).mpr
    (toggle.mpr u)
  rw [Nat.add_right_comm x 1,← Nat.add_assoc y] at q
  exact (shift (d:=2) (a:=1) (b:=1) (by decide) ⟨1,by decide,0,0,rfl,rfl⟩ _ _).mp q

def bitAt (t : Claim n) := discord t.row.d t.row.x t.row.y
def Binary (ts : List (Claim n)) := ∀ t,t∈ts → t.row.d=2

theorem repair (p : Claim n) (d : p.row.d=2) (f : Row n) (i : Fin n)
    (a : bitAt p i=true) (bad : ¬Holds p f) : Holds p (flip f i) := by
  let q : Claim n := {p with left:=p.left+1}
  have e (g : Row n) : Holds q g ↔ ¬Holds p g := by
    unfold Holds q
    dsimp only
    rw [d,←Nat.add_assoc]
    exact toggle
  have u := flip_ok q f ((e f).mpr bad) i
  have no : ¬Holds q (flip f i) := by
    intro h
    have w : bitAt p i=false := u.mp h
    rw [w] at a
    contradiction
  by_cases h : answer p (flip f i)=true
  · exact (answer_ok ..).mp h
  exact False.elim (no ((e _).mpr (fun r=>h ((answer_ok ..).mpr r))))
#print axioms repair


def clearAt (p : Claim n) (i : Fin n) (t : Claim n) :=
  if bitAt t i then combine t p else t

theorem cleared (p : Claim n) (i : Fin n) (a : bitAt p i=true)
    (d : p.row.d=2) (t : Claim n) (e : t.row.d=2) :
    bitAt (clearAt p i t) i=false := by
  unfold clearAt
  cases h : bitAt t i
  · exact h
  change discord t.row.d (.merge t.row.x p.row.x) (.merge t.row.y p.row.y) i=false
  apply (discord_ok t.row.pos ..).mpr
  have ne (u : Claim n) (g : u.row.d=2) (b : bitAt u i=true) :
      ¬Same 2 (aggregate u.row.x i) (aggregate u.row.y i) := by
    intro r
    rw [←g] at r
    have z : bitAt u i=false := (discord_ok u.row.pos ..).mpr r
    rw [z] at b;contradiction
  rw [e]
  exact paired (ne t e h) (ne p d a)

theorem persist (p : Claim n) (i j : Fin n) (t : Claim n)
    (d : t.row.d=p.row.d) (u : bitAt t j=false) (v : bitAt p j=false) :
    bitAt (clearAt p i t) j=false := by
  unfold clearAt
  split
  · change discord t.row.d (.merge t.row.x p.row.x) (.merge t.row.y p.row.y) j=false
    apply (discord_ok t.row.pos ..).mpr
    have w := (discord_ok p.row.pos ..).mp v
    rw [←d] at w
    exact (shift t.row.pos w _ _).mpr ((discord_ok t.row.pos ..).mp u)
  exact u

def reduced (ts : List (Claim n)) (p : Claim n) (i : Fin n) := ts.map (clearAt p i)
def Quiet (ts : List (Claim n)) (k : Nat) :=
  ∀ j : Fin n,k≤j.val → ∀ t,t∈ts → bitAt t j=false

theorem criterion (ts : List (Claim n)) (p : Claim n) (i : Fin n) (f : Row n) :
    Fits (reduced ts p i) f ↔ ∀ t,t∈ts → Holds (clearAt p i t) f := by
  unfold Fits
  induction ts with
  | nil => exact ⟨fun _ _ h=> (nomatch h),fun _ _ h=> (nomatch h)⟩
  | cons t ts ih =>
    constructor
    · intro a u g
      cases g with
      | head => exact a _ (.head _)
      | tail _ m => exact ih.mp (fun v h=>a v (.tail _ h)) _ m
    intro a u g
    cases g with
    | head => exact a _ (.head _)
    | tail _ m => exact ih.mpr (fun v h=>a v (.tail _ h)) _ m

theorem equivalence (ts : List (Claim n)) (bin : Binary ts) (p : Claim n) (mem : p∈ts)
    (i : Fin n) (f : Row n) (e : Holds p f) :
    Fits (reduced ts p i) f ↔ Fits ts f := by
  have q (t) (h : t∈ts) : Holds (clearAt p i t) f ↔ Holds t f := by
    unfold clearAt
    split
    · exact add_row t p ((bin t h).trans (bin p mem).symm) f e
    exact Iff.rfl
  apply (criterion ..).trans
  exact ⟨fun a t h=>(q t h).mp (a t h),fun a t h=>(q t h).mpr (a t h)⟩

private theorem push (P : Claim n → Prop) (ts : List (Claim n)) (p : Claim n) (i : Fin n)
    (u : ∀ t,t∈ts → P (clearAt p i t)) : ∀ r,r∈reduced ts p i → P r := by
  induction ts with
  | nil => intro _ g;contradiction
  | cons t ts ih =>
    intro r g
    cases g with
    | head => exact u t (.head _)
    | tail _ m => exact ih (fun v h=>u v (.tail _ h)) _ m

theorem decrease (ts : List (Claim n)) (bin : Binary ts) (p : Claim n) (mem : p∈ts)
    (i : Fin n) (a : bitAt p i=true) (q : Quiet ts (i.val+1)) :
    Binary (reduced ts p i) ∧ Quiet (reduced ts p i) i.val := by
  constructor
  · apply push (fun t=>t.row.d=2) ts p i
    intro t h
    unfold clearAt
    split <;> exact bin t h
  intro j l
  apply push (fun t=>bitAt t j=false) ts p i
  intro t h
  by_cases e : j=i
  · rw [e];exact cleared p i a (bin p mem) t (bin t h)
  have g := q j (Nat.lt_of_le_of_ne l (fun r=>e (Fin.ext r.symm)))
  exact persist p i j t ((bin t h).trans (bin p mem).symm) (g t h) (g p mem)
#print axioms cleared
#print axioms equivalence
#print axioms decrease

def restore (ts : List (Claim n)) (bin : Binary ts) (p : Claim n) (mem : p∈ts)
    (i : Fin n) (a : bitAt p i=true) (q : Quiet (reduced ts p i) i.val) :
    Certificate (reduced ts p i) → Certificate ts
  | .conflict no => .conflict (fun f h=>no f ((equivalence ts bin p mem i f (h p mem)).mpr h))
  | .witness f ok =>
    if e : answer p f=true then .witness f ((equivalence ts bin p mem i f ((answer_ok ..).mp e)).mp ok)
    else .witness (flip f i) (by
      apply (equivalence ts bin p mem i _ (repair p (bin p mem) f i a
        (fun g=>e ((answer_ok ..).mpr g)))).mp
      apply (all_ok ..).mp
      have z := (mask_ok ..).mpr (q i (Nat.le_refl _))
      rw [all_stable _ (flip f i) f _]
      · exact (all_ok ..).mpr ok
      intro j h
      exact if_neg (fun r : j=i=>by rw [r,z] at h;contradiction))

inductive Pivot (ts : List (Claim n)) (i : Fin n) where
  | found (p : Claim n) (mem : p∈ts) (active : bitAt p i=true)
  | absent (missing : ∀ t,t∈ts → bitAt t i=false)

def pick (i : Fin n) : (ts : List (Claim n)) → Pivot ts i
  | [] => .absent (fun _ h=>nomatch h)
  | t::ts =>
    if e : bitAt t i=true then .found t (.head _) e
    else match pick i ts with
      | .found u m b => .found u (.tail _ m) b
      | .absent quiet => .absent (by
        intro v g
        cases g with
        | head => exact Bool.eq_false_iff.mpr e
        | tail _ m => exact quiet _ m)

/-- A single recursive subproblem per column, followed by pivot restoration.
The expression size of combined wirings is not bounded here. -/
def eliminate : (k : Nat) → k≤n → (ts : List (Claim n)) → Binary ts → Quiet ts k → Certificate ts
  | 0,_,ts,_,q =>
    if a : all ts (fun _=>false)=true then .witness _ ((all_ok ..).mp a)
    else .conflict (by
      intro f h
      apply a
      rw [all_stable _ _ f _]
      · exact (all_ok ..).mpr h
      intro i g
      have u := (mask_ok ..).mpr (q i (Nat.zero_le _))
      rw [u] at g;contradiction)
  | k+1,l,ts,bin,q =>
    let i : Fin n := ⟨k,l⟩
    match pick i ts with
    | .absent missing =>
      eliminate k (Nat.le_of_lt l) ts bin (by
        intro j h
        by_cases r : j=i
        · rw [r];exact missing
        exact q j (Nat.lt_of_le_of_ne h (fun e=>r (Fin.ext e.symm))))
    | .found p m a =>
      have g := decrease ts bin p m i a q
      restore ts bin p m i a g.2 (eliminate k (Nat.le_of_lt l) (reduced ts p i) g.1 g.2)

def gauss (ts : List (Claim n)) (bin : Binary ts) : Certificate ts :=
  eliminate n (Nat.le_refl _) ts bin (fun j h=>False.elim (Nat.not_lt_of_ge h j.isLt))

def width (ts : List (Claim n)) (bin : Binary ts) : Nat :=
  match gauss ts bin with
  | .witness _ _ => countOn (mask ts)
  | .conflict _ => 0

theorem exact (ts : List (Claim n)) (bin : Binary ts) :
    width ts bin=height (compile ts) := by
  unfold width
  cases gauss ts bin with
  | witness f ok => exact ((exact_price ts).2.2.2.1 ⟨f,ok⟩).symm
  | conflict no => exact ((exact_price ts).2.2.2.2 no).symm
#print axioms restore
#print axioms pick
#print axioms eliminate
#print axioms gauss
#print axioms exact

private theorem two : Binary [ab,bc,ac] := by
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
#eval (width [bc,ac] (fun t h=>two t (.tail _ h)),width [ab,bc,ac] two)
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity
