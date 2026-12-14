import TurnPack
set_option autoImplicit false
namespace TurnFlux.Pivot.Sort
abbrev Run := List Nat
def len : Run → Nat
  | [] => 0
  | _::xs => len xs+1

def entry : Run → Nat → Nat
  | [],_ => 0
  | x::_,0 => x
  | _::xs,t+1 => entry xs t

def Has (x : Nat) : Run → Prop
  | [] => False
  | y::ys => x=y ∨ Has x ys

variable {x y i j a b h f : Nat} {L R U : Run}

theorem loc (e : Has x L) : ∃ i, i<len L ∧ entry L i=x := by
  induction L with
  | nil => exact False.elim e
  | cons z l ih =>
    rcases e with t|t
    · exact ⟨0,Nat.succ_pos _,t.symm⟩
    obtain ⟨i,v,w⟩ := ih t
    exact ⟨i+1,Nat.succ_lt_succ v,w⟩

theorem mem (u : i<len L) : Has (entry L i) L := by
  induction L generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ u)
  | cons z l ih =>
    cases i
    · exact .inl rfl
    exact .inr (ih (Nat.lt_of_succ_lt_succ u))

structure Rule where
  ok : Nat → Prop
  cmp : Nat → Nat → Bool
  reverse : ∀ x y, ok x → ok y → (¬cmp x y=true) → cmp y x=true
  trans : ∀ x y z, ok x → ok y → ok z → cmp x y=true → cmp y z=true → cmp x z=true

variable {r : Rule}
def Clean (r : Rule) : Run → Prop
  | [] => True
  | x::xs => r.ok x ∧ Clean r xs ∧ ∀ y, Has y xs → r.cmp x y=true

theorem clean_mem (s : Clean r L) (v : Has x L) : r.ok x := by
  induction L with
  | nil => exact False.elim v
  | cons z l ih =>
    rcases v with t|t
    · subst x;exact s.1
    exact ih s.2.1 t

theorem ordered (s : Clean r L) (u : i<j) (v : j<len L) :
    r.cmp (entry L i) (entry L j)=true := by
  induction L generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ v)
  | cons z l ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ u)
    | succ j =>
      cases i
      · exact s.2.2 _ (mem (Nat.lt_of_succ_lt_succ v))
      exact ih s.2.1 (Nat.lt_of_succ_lt_succ u) (Nat.lt_of_succ_lt_succ v)

structure Result where
  data : Run
  tests : Nat
  deriving Repr

def prepend (x : Nat) (a : Result) : Result := ⟨x::a.data,a.tests+1⟩

def merge (r : Rule) : Nat → Run → Run → Result
 | 0,_,_ => ⟨[],0⟩
 | _+1,[],ys => ⟨ys,0⟩
 | _+1,x::xs,[] => ⟨x::xs,0⟩
 | n+1,x::xs,y::ys =>
   if r.cmp x y then prepend x (merge r n xs (y::ys))
   else prepend y (merge r n (x::xs) ys)

structure Joined (r : Rule) (L R : Run) (v : Result) : Prop where
  count : len v.data=len L+len R
  tests : v.tests≤len L+len R
  clean : Clean r v.data
  source : ∀ x, Has x v.data ↔ Has x L ∨ Has x R

theorem swap {v : Result} (e : Joined r L R v) : Joined r R L v :=
  ⟨e.count.trans (Nat.add_comm _ _),by rw [Nat.add_comm];exact e.tests,e.clean,
   fun x => (e.source x).trans ⟨Or.symm,Or.symm⟩⟩

theorem attach {v : Result} (p : Clean r (x::L)) (q : Clean r (y::R))
    (d : r.cmp x y=true) (e : Joined r L (y::R) v) : Joined r (x::L) (y::R) (prepend x v) := by
  have t : len (x::L)+len (y::R)=len L+len (y::R)+1 := Nat.succ_add _ _
  refine ⟨?_,?_,⟨p.1,e.clean,?_⟩,?_⟩
  · rw [t,←e.count];rfl
  · rw [t];exact Nat.succ_le_succ e.tests
  · intro z b
    rcases (e.source z).mp b with g|g
    · exact p.2.2 z g
    rcases g with w|w
    · subst z; exact d
    exact r.trans x y z p.1 q.1 (clean_mem q.2.1 w) d (q.2.2 z w)
  intro z
  constructor
  · rintro (a|a)
    · exact .inl (.inl a)
    exact ((e.source z).mp a).imp Or.inr id
  rintro ((a|a)|a)
  · exact .inl a
  · exact .inr ((e.source z).mpr (.inl a))
  exact .inr ((e.source z).mpr (.inr a))

theorem merged (p : Clean r L) (q : Clean r R) (u : len L+len R≤f) :
    Joined r L R (merge r f L R) := by
  induction f generalizing L R with
  | zero =>
    cases L with
    | nil =>
      cases R with
      | nil => exact ⟨rfl,Nat.zero_le _,True.intro,fun _ =>
          ⟨Or.inl,fun e => e.elim id id⟩⟩
      | cons y ys => rw [len,Nat.zero_add] at u; exact False.elim (Nat.not_succ_le_zero _ u)
    | cons x xs => rw [len,Nat.succ_add] at u;exact False.elim (Nat.not_succ_le_zero _ u)
  | succ f ih =>
    cases L with
    | nil =>
      rw [merge]
      exact ⟨(Nat.zero_add _).symm,Nat.zero_le _,q,fun _ =>
        ⟨Or.inr,fun e => e.elim False.elim id⟩⟩
    | cons x xs =>
      cases R with
      | nil =>
        rw [merge]
        exact ⟨rfl,Nat.zero_le _,p,fun _ => ⟨Or.inl,fun e => e.elim id False.elim⟩⟩
      | cons y ys =>
        rw [merge]
        split
        next d =>
          rw [len,Nat.succ_add] at u
          exact attach p q d (ih p.2.1 q (Nat.le_of_succ_le_succ u))
        next d =>
          exact swap (attach q p (r.reverse _ _ p.1 q.1 d)
            (swap (ih p q.2.1 (Nat.le_of_succ_le_succ u))))
#print axioms loc
#print axioms ordered
#print axioms attach
#print axioms merged

def combine (r : Rule) (l t : Result) : Result :=
  let z := merge r (len l.data+len t.data) l.data t.data
  ⟨z.data,l.tests+t.tests+z.tests⟩

def cnt (h u : Nat) := width h+u

theorem splitCount (h u : Nat) :
    cnt (h+1) u=cnt h 1+cnt h u := by
  unfold cnt
  rw [width,Nat.add_assoc]

def sort (r : Rule) (src : Nat → Nat) : Nat → Nat → Nat → Result
 | 0,0,_ => ⟨[],0⟩
 | 0,_+1,a => ⟨[src a],0⟩
 | h+1,u,a => combine r (sort r src h 1 a) (sort r src h u (a+cnt h 1))

structure Spec (r : Rule) (src : Nat → Nat) (a h u : Nat) (v : Result) : Prop where
  count : len v.data=cnt h u
  tests : v.tests≤cnt h u*h
  clean : Clean r v.data
  source : ∀ i, a≤i → i<a+cnt h u → Has (src i) v.data

variable {src : Nat → Nat} {u : Nat}
theorem distribute (a b c : Nat) : (a+b)*c=a*c+b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ,ih,Nat.mul_succ,Nat.mul_succ,Nat.add_assoc,
      ←Nat.add_assoc (b*c),Nat.add_comm (b*c) a,Nat.add_assoc a,Nat.add_assoc]
theorem sorted (ok : ∀ i, r.ok (src i)) (small : u≤1) (h a : Nat) :
    Spec r src a h u (sort r src h u a) := by
  induction h generalizing u a with
  | zero =>
    cases u with
    | zero =>
      refine ⟨rfl,Nat.zero_le _,True.intro,?_⟩
      intro i l v
      exact False.elim (Nat.not_lt_of_ge l v)
    | succ u =>
      have e := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ small)
      subst u
      refine ⟨rfl,Nat.zero_le _,⟨ok a,True.intro,fun _ h => False.elim h⟩,?_⟩
      intro i l v
      exact .inl (congrArg src (Nat.le_antisymm (Nat.le_of_lt_succ v) l))
  | succ h ih =>
    have p := ih (Nat.le_refl 1) a
    have q := ih small (a+cnt h 1)
    have z := merged p.clean q.clean (Nat.le_refl _)
    rw [sort,combine]
    refine ⟨?_,?_,z.clean,?_⟩
    · dsimp only
      rw [z.count,p.count,q.count,splitCount]
    · dsimp only
      have t := Nat.add_le_add (Nat.add_le_add p.tests q.tests) z.tests
      rw [p.count,q.count,←distribute,←splitCount,←Nat.mul_succ] at t
      rw [p.count,q.count,←splitCount]
      exact t
    intro i l v
    apply (z.source _).mpr
    by_cases g : i<a+cnt h 1
    · exact .inl (p.source _ l g)
    rw [splitCount,←Nat.add_assoc] at v
    exact .inr (q.source _ (Nat.le_of_not_gt g) v)

#print axioms splitCount
#print axioms sorted
end TurnFlux.Pivot.Sort


