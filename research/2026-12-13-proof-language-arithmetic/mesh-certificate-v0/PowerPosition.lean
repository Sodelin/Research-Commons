import PowerPivot
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
variable {n : Nat}
abbrev Row (n : Nat) := Fin n → Bool
def verdict (m : Nat) (f : Row n) := decide (m≤countOn f)
def FitsList (m : Nat) (xs : List (Row n)) (p : Policy n) :=
  ∀ f,f∈xs → readRow f p=verdict m f

theorem physical (m : Nat) (xs : List (Row n)) (p : Policy n) :
    FitsList m xs p ↔ Rows m (fun _=>false) (fun _=>true) (fun f=>f∈xs) p := by
  constructor
  · intro ok f _ _ mem
    rw [Slack.match_exact,ok _ mem]
    exact Iff.trans ⟨of_decide_eq_true,decide_eq_true⟩ (uniform_iff m f).symm
  intro ok f mem
  have t := ok f (fun _ h=>nomatch h) (fun _ _=>rfl) mem
  rw [Slack.match_exact] at t
  have e : readRow f p=true ↔ verdict m f=true := (t.trans (uniform_iff m f)).trans
    ⟨decide_eq_true,of_decide_eq_true⟩
  cases a : readRow f p <;> cases b : verdict m f <;> first | rfl | rw [a,b] at e;exact (Bool.false_ne_true (e.mp rfl)).elim | rw [a,b] at e;exact (Bool.false_ne_true (e.mpr rfl)).elim

def same (m : Nat) (b : Bool) : List (Row n) → Bool
  | [] => true
  | f::xs => if verdict m f=b then same m b xs else false

theorem same_ok (m : Nat) (b : Bool) (xs : List (Row n)) :
    same m b xs=true ↔ FitsList m xs (.stop b) := by
  induction xs with
  | nil => exact ⟨(fun _ _ l=>nomatch l),fun _=>rfl⟩
  | cons f xs ih =>
    rw [same]
    constructor
    · intro h g mem
      split at h
      next eq =>
        cases mem with
        | head => exact eq.symm
        | tail _ t => exact ih.mp h _ t
      contradiction
    intro h
    rw [if_pos (show verdict m f=b from (h f (.head _)).symm)]
    exact ih.mpr (fun g t=>h g (.tail _ t))

def slice (i : Fin n) (b : Bool) : List (Row n) → List (Row n)
  | [] => []
  | f::xs => if f i=b then f::slice i b xs else slice i b xs

theorem sliced (i : Fin n) (b : Bool) (xs : List (Row n)) (f : Row n) :
    f∈slice i b xs ↔ f∈xs ∧ f i=b := by
  induction xs with
  | nil => exact ⟨(fun h=>nomatch h),(fun h=>nomatch h.1)⟩
  | cons g xs ih =>
    rw [slice]
    split
    next t =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _,t⟩
        | tail _ m => exact ⟨.tail _ (ih.mp m).1,(ih.mp m).2⟩
      rintro ⟨h,s⟩
      cases h with
      | head => exact .head _
      | tail _ m => exact .tail _ (ih.mpr ⟨m,s⟩)
    next t =>
      constructor
      · intro m; exact ⟨.tail _ (ih.mp m).1,(ih.mp m).2⟩
      rintro ⟨h,s⟩
      cases h with
      | head => contradiction
      | tail _ m => exact ih.mpr ⟨m,s⟩

def anyIndex (p : Fin n → Bool) : (k : Nat) → k≤n → Bool
  | 0,_ => false
  | k+1,h => if p ⟨k,h⟩ then true else anyIndex p k (Nat.le_of_lt h)

theorem any_ok (p : Fin n → Bool) (k) (h : k≤n) :
    anyIndex p k h=true ↔ ∃ i : Fin n,i.val<k ∧ p i=true := by
  induction k with
  | zero => exact ⟨(fun t=>nomatch t),fun ⟨_,l,_⟩=>(Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    rw [anyIndex]
    split
    next t => exact ⟨fun _=>⟨⟨k,h⟩,Nat.lt_succ_self _,t⟩,fun _=>rfl⟩
    next t =>
      constructor
      · intro r
        obtain ⟨i,l,s⟩ := (ih _).mp r
        exact ⟨i,Nat.lt_succ_of_lt l,s⟩
      rintro ⟨i,l,s⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with g|g
      · rw [show i=⟨k,h⟩ from Fin.ext g] at s; contradiction
      exact (ih _).mpr ⟨i,g,s⟩

#print axioms physical
#print axioms same_ok
#print axioms sliced
#print axioms any_ok

def Can (m d : Nat) (xs : List (Row n)) :=
  ∃ p : Policy n,height p≤d ∧ FitsList m xs p

def Leaf (m : Nat) (xs : List (Row n)) := ∃ b,FitsList m xs (.stop b)

theorem noRead (m : Nat) (xs : List (Row n)) : Can m 0 xs ↔ Leaf m xs := by
  constructor
  · rintro ⟨p,l,g⟩
    cases p with
    | stop b => exact ⟨b,g⟩
    | ask i a b => exact (Nat.not_succ_le_zero _ l).elim
  rintro ⟨b,g⟩
  exact ⟨.stop b,Nat.le_refl _,g⟩

theorem peel (m d : Nat) (xs : List (Row n)) :
    Can m (d+1) xs ↔ Leaf m xs ∨
      ∃ i, Can m d (slice i false xs) ∧ Can m d (slice i true xs) := by
  constructor
  · rintro ⟨p,l,g⟩
    cases p with
    | stop b => exact Or.inl ⟨b,g⟩
    | ask i a b =>
      rw [height] at l
      have r := Nat.le_of_succ_le_succ l
      refine Or.inr ⟨i,⟨a,Nat.le_trans (both ..).1 r,?_⟩,⟨b,Nat.le_trans (both ..).2 r,?_⟩⟩
      · intro f s
        obtain ⟨e,t⟩ := (sliced ..).mp s
        have q := g f e
        rw [readRow,t] at q;exact q
      intro f s
      obtain ⟨e,t⟩ := (sliced ..).mp s
      have q := g f e
      rw [readRow,t] at q;exact q
  rintro (⟨b,g⟩|⟨i,⟨a,l,x⟩,⟨b,r,y⟩⟩)
  · exact ⟨.stop b,Nat.zero_le _,g⟩
  refine ⟨.ask i a b,?_,?_⟩
  · rw [height]
    apply Nat.succ_le_succ
    change (if _ then _ else _)≤d
    split;exact r;exact l
  intro f s
  rw [readRow]
  cases t : f i
  · exact x _ ((sliced ..).mpr ⟨s,t⟩)
  exact y _ ((sliced ..).mpr ⟨s,t⟩)

def search (m : Nat) : Nat → List (Row n) → Bool
  | 0,xs => same m false xs || same m true xs
  | d+1,xs => (same m false xs || same m true xs) || anyIndex (fun i=>
      search m d (slice i false xs) && search m d (slice i true xs)) n (Nat.le_refl _)

private theorem eitherB {x y : Bool} : (x || y)=true ↔ x=true ∨ y=true := by
  cases x
  · exact ⟨Or.inr,fun h=>h.elim (fun g=>nomatch g) id⟩
  exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
private theorem bothB {x y : Bool} : (x && y)=true ↔ x=true ∧ y=true := by
  cases x
  · exact ⟨(fun t=>nomatch t),fun h=>h.1⟩
  exact ⟨fun t=>⟨rfl,t⟩,fun h=>h.2⟩

theorem search_exact (m d : Nat) (xs : List (Row n)) :
    search m d xs=true ↔ Can m d xs := by
  have base (ys : List (Row n)) : (same m false ys || same m true ys)=true ↔ Leaf m ys := by
    apply eitherB.trans
    constructor
    · exact fun h=>h.elim (fun r=>⟨false,(same_ok ..).mp r⟩) (fun r=>⟨true,(same_ok ..).mp r⟩)
    rintro ⟨b,t⟩
    cases b
    · exact Or.inl ((same_ok ..).mpr t)
    exact Or.inr ((same_ok ..).mpr t)
  induction d generalizing xs with
  | zero => exact (base xs).trans (noRead ..).symm
  | succ d ih =>
    rw [search]
    apply eitherB.trans
    apply Iff.trans _ (peel ..).symm
    constructor
    · rintro (s|s)
      · exact Or.inl ((base _).mp s)
      obtain ⟨i,_,w⟩ := (any_ok ..).mp s
      obtain ⟨a,b⟩ := bothB.mp w
      exact Or.inr ⟨i,(ih _).mp a,(ih _).mp b⟩
    rintro (s|⟨i,a,b⟩)
    · exact Or.inl ((base _).mpr s)
    apply Or.inr
    apply (any_ok ..).mpr
    exact ⟨i,i.isLt,bothB.mpr ⟨(ih _).mpr a,(ih _).mpr b⟩⟩
#print axioms search_exact

def Uniform (m : Nat) (xs : List (Row n)) :=
  ∀ f,f∈xs → ∀ g,g∈xs → verdict m f=verdict m g

theorem uniform_leaf (m : Nat) (xs : List (Row n)) :
    Leaf m xs ↔ Uniform m xs := by
  constructor
  · rintro ⟨b,t⟩ f u g v
    have a : b=verdict m f := t f u
    have c : b=verdict m g := t g v
    exact a.symm.trans c
  intro h
  cases xs with
  | nil => exact ⟨false,fun _ l=>nomatch l⟩
  | cons f xs => exact ⟨verdict m f,fun g l=>h f (.head _) g l⟩

def Separates (m : Nat) (xs : List (Row n)) (i : Fin n) :=
  ∀ f,f∈xs → ∀ g,g∈xs → f i=g i → verdict m f=verdict m g

theorem oneRead (m : Nat) (xs : List (Row n)) :
    search m 1 xs=true ↔ Uniform m xs ∨ ∃ i,Separates m xs i := by
  apply (search_exact ..).trans
  apply (peel ..).trans
  have basic (ys : List (Row n)) := (noRead m ys).trans (uniform_leaf m ys)
  constructor
  · rintro (s|⟨i,a,b⟩)
    · exact Or.inl ((uniform_leaf ..).mp s)
    refine Or.inr ⟨i,?_⟩
    intro f u g v e
    cases t : f i
    · exact (basic _).mp a f ((sliced ..).mpr ⟨u,t⟩) g ((sliced ..).mpr ⟨v,e.symm.trans t⟩)
    exact (basic _).mp b f ((sliced ..).mpr ⟨u,t⟩) g ((sliced ..).mpr ⟨v,e.symm.trans t⟩)
  rintro (s|⟨i,s⟩)
  · exact Or.inl ((uniform_leaf ..).mpr s)
  have side (b) : Can m 0 (slice i b xs) := by
    apply (basic _).mpr
    intro f u g v
    obtain ⟨l,a⟩ := (sliced ..).mp u
    obtain ⟨r,c⟩ := (sliced ..).mp v
    exact s f l g r (a.trans c.symm)
  exact Or.inr ⟨i,side _,side _⟩
#print axioms uniform_leaf
#print axioms oneRead
-- 000, 011, 101, 110 at threshold 2. Then 0111 vs 1000,1100,1010,1001 at threshold 3; only first (inverted) works..
#eval let xs : List (Row 3) := [fun _=>false,fun i=>decide (i.val≠0),
        fun i=>decide (i.val≠1),fun i=>decide (i.val≠2)]
      [search 2 0 xs, search 2 1 xs, search 2 2 xs,
       search 3 1 (n:=4) [fun i=>decide (i.val≠0),fun i=>decide (i.val=0),
         fun i=>decide (i.val=0 ∨ i.val=1),fun i=>decide (i.val=0 ∨ i.val=2),
         fun i=>decide (i.val=0 ∨ i.val=3)]]
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
