import PowerPosition
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
variable {n : Nat}

def Hits (m : Nat) (xs : List (Row n)) (q : List (Fin n)) :=
  ∀ f,f∈xs → ∀ g,g∈xs → verdict m f ≠ verdict m g → ∃ i,i∈q ∧ f i ≠ g i

def Fixed (m : Nat) (xs : List (Row n)) (d : Nat) :=
  ∃ q : List (Fin n),q.length≤d ∧ ∃ decode : List Bool → Bool,
    FitsList m xs (block q (fun bs=>.stop (decode bs)))

def lookup (m : Nat) (q : List (Fin n)) (bs : List Bool) : List (Row n) → Bool
  | [] => false
  | f::xs => if q.map f=bs then verdict m f else lookup m q bs xs

theorem locate (q : List (Fin n)) (f g : Row n) (e : q.map f ≠ q.map g) :
    ∃ i,i∈q ∧ f i ≠ g i := by
  induction q with
  | nil => exact (e rfl).elim
  | cons i q ih =>
    by_cases t : f i=g i
    · obtain ⟨j,l,s⟩ := ih (fun h=>e (by rw [List.map_cons,List.map_cons,h,t]))
      exact ⟨j,.tail _ l,s⟩
    exact ⟨i,.head _,t⟩

theorem consistent (q : List (Fin n)) (f g : Row n) (e : q.map f=q.map g) :
    ∀ i,i∈q → f i=g i := by
  induction q with
  | nil => intro i t;nomatch t
  | cons j q ih =>
    rw [List.map_cons,List.map_cons] at e
    have p := List.cons.inj e
    intro i t
    cases t with
    | head => exact p.1
    | tail _ l => exact ih p.2 _ l

theorem lookup_ok (m : Nat) (q : List (Fin n)) (xs : List (Row n)) (t : Hits m xs q)
    (g : Row n) (l : g∈xs) : lookup m q (q.map g) xs=verdict m g := by
  induction xs with
  | nil => nomatch l
  | cons f xs ih =>
    rw [lookup]
    split
    next eq =>
      by_cases r : verdict m f=verdict m g
      · exact r
      obtain ⟨i,a,b⟩ := t f (.head _) g l r
      exact (b (consistent q f g eq i a)).elim
    next diff =>
      apply ih (fun u a v b=>t u (.tail _ a) v (.tail _ b))
      cases l with
      | head => exact (diff rfl).elim
      | tail _ k => exact k

theorem fixed_iff (m : Nat) (xs : List (Row n)) (d : Nat) :
    Fixed m xs d ↔ ∃ q : List (Fin n),q.length≤d ∧ Hits m xs q := by
  constructor
  · rintro ⟨q,l,k,ok⟩
    refine ⟨q,l,?_⟩
    intro f a g b opp
    apply locate
    intro eq
    have x := ok f a
    have y := ok g b
    rw [block_read,eq] at x
    rw [block_read] at y
    exact opp (x.symm.trans y)
  rintro ⟨q,l,t⟩
  refine ⟨q,l,fun bs=>lookup m q bs xs,?_⟩
  intro f a
  rw [block_read]
  exact lookup_ok m q xs t f a

#print axioms locate
#print axioms consistent
#print axioms lookup_ok
#print axioms fixed_iff

private theorem occurs (a : Fin n) (q : List (Fin n)) : a∈q ∨ ¬a∈q := by
  induction q with
  | nil => exact Or.inr (fun h=>nomatch h)
  | cons b xs ih =>
    by_cases e : a=b
    · subst b;exact Or.inl (.head _)
    rcases ih with t|t
    · exact Or.inl (.tail _ t)
    apply Or.inr
    intro h
    cases h with
    | head => exact e rfl
    | tail _ m => exact t m

theorem dedup (q : List (Fin n)) :
    ∃ r : List (Fin n),r.Nodup ∧ r.length≤q.length ∧ ∀ i,i∈q → i∈r := by
  induction q with
  | nil => exact ⟨[],.nil,Nat.le_refl _,fun _ l=>nomatch l⟩
  | cons a xs ih =>
    obtain ⟨r,t,l,u⟩ := ih
    rcases occurs a r with e|e
    · refine ⟨r,t,Nat.le_succ_of_le l,?_⟩
      intro i h
      cases h with
      | head => exact e
      | tail _ m => exact u i m
    refine ⟨a::r,.cons (fun _ m s=>e (s.symm ▸ m)) t,Nat.succ_le_succ l,?_⟩
    intro i h
    cases h with
    | head => exact .head _
    | tail _ m => exact .tail _ (u i m)

theorem distinct_iff (m : Nat) (xs : List (Row n)) (d : Nat) :
    Fixed m xs d ↔ ∃ q : List (Fin n),q.Nodup ∧ q.length≤d ∧ Hits m xs q := by
  apply (fixed_iff ..).trans
  constructor
  · rintro ⟨q,l,h⟩
    obtain ⟨r,t,c,u⟩ := dedup q
    refine ⟨r,t,Nat.le_trans c l,?_⟩
    intro f a g b opp
    obtain ⟨i,v,e⟩ := h f a g b opp
    exact ⟨i,u _ v,e⟩
  rintro ⟨q,_,l,h⟩;exact ⟨q,l,h⟩
#print axioms distinct_iff

def A : Fin 3 := ⟨0,Nat.zero_lt_succ _⟩
def B : Fin 3 := ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
def C : Fin 3 := ⟨2,Nat.lt_succ_self _⟩
def lowLeft : Row 3 := fun i=>decide (i.val=2)
def highLeft := put lowLeft B true
def highRight := put lowLeft A true
def lowRight := put highRight C false
def fork := [lowLeft,highLeft,lowRight,highRight]

theorem forced (q : List (Fin 3)) (hit : Hits 2 fork q) :
    A ∈ q ∧ B ∈ q ∧ C ∈ q := by
  have a : lowLeft∈fork := .head _
  have b : highLeft∈fork := .tail _ (.head _)
  have c : lowRight∈fork := .tail _ (.tail _ (.head _))
  have d : highRight∈fork := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨i,x,h⟩ := hit lowLeft a highRight d (show false≠true from Bool.false_ne_true)
  obtain ⟨j,y,t⟩ := hit lowLeft a highLeft b (show false≠true from Bool.false_ne_true)
  obtain ⟨k,z,r⟩ := hit highRight d lowRight c (show true≠false from fun t=>Bool.false_ne_true t.symm)
  have e : i=A := by
    by_cases l : i=A
    · exact l
    exact (h (show highRight i=lowLeft i from if_neg l).symm).elim
  have f : j=B := by
    by_cases l : j=B
    · exact l
    exact (t (show highLeft j=lowLeft j from if_neg l).symm).elim
  have g : k=C := by
    by_cases l : k=C
    · exact l
    exact (r (show lowRight k=highRight k from if_neg l).symm).elim
  subst i;subst j;subst k
  exact ⟨x,y,z⟩

private theorem needsTwo {a b : Fin 3} {xs : List (Fin 3)}
    (e : a≠b) (l : a∈xs) (r : b∈xs) : 2≤xs.length := by
  cases xs with
  | nil => nomatch l
  | cons i xs =>
    cases xs with
    | nil =>
      cases l with
      | head => cases r with
        | head => exact (e rfl).elim
        | tail _ t => nomatch t
      | tail _ t => nomatch t
    | cons j xs => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

private theorem dropHead {a b : Fin 3} {xs : List (Fin 3)}
    (e : a≠b) (l : a∈b::xs) : a∈xs := by
  cases l with
  | head => exact (e rfl).elim
  | tail _ h => exact h

theorem fixed_lower (d : Nat) (h : Fixed 2 fork d) : 3≤d := by
  obtain ⟨q,l,hit⟩ := (fixed_iff ..).mp h
  obtain ⟨a,b,c⟩ := forced q hit
  apply Nat.le_trans _ l
  cases q with
  | nil => nomatch a
  | cons i xs =>
    apply Nat.succ_le_succ
    by_cases t : A=i
    · subst i;exact needsTwo (by decide) (dropHead (by decide) b) (dropHead (by decide) c)
    by_cases v : B=i
    · subst i;exact needsTwo (by decide) (dropHead (by decide) a) (dropHead (by decide) c)
    exact needsTwo (by decide) (dropHead t a) (dropHead v b)
#print axioms forced
#print axioms fixed_lower


theorem exact_fork :
    (Fixed 2 fork 3 ∧ ∀ d,Fixed 2 fork d → 3≤d) ∧
    (Can 2 2 fork ∧ ∀ d,Can 2 d fork → 2≤d) := by
  refine ⟨⟨?_,fixed_lower⟩,⟨(search_exact ..).mp rfl,?_⟩⟩
  · refine ⟨[A,B,C],Nat.le_refl _,fun bs=>decide (2≤tally bs),?_⟩
    intro f h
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
          | tail _ h => nomatch h
  intro d h
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨p,l,x⟩ := h
  have t := (search_exact 2 1 fork).mpr ⟨p,Nat.le_trans l (Nat.le_of_lt_succ lt),x⟩
  exact Bool.false_ne_true t

#print axioms exact_fork
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
