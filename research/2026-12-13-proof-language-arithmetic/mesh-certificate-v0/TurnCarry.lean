import TurnSentinel
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address.Online
open CircleChart (Vertex UnitVertex)
variable {h i j m n : Nat} {F : Nat → Vertex}

-- A binary counter, little-endian. Each occupied slot holds the absolute
-- start and the complete coordinate bank for that block (old blocks last).
inductive Forest : Nat → Type where
  | empty {h} : Forest h
  | gap {h} : Forest (h+1) → Forest h
  | full {h} : Nat → Bank Vertex h → Forest (h+1) → Forest h

def slots : {h : Nat} → Forest h → Nat
  | _,.empty => 0
  | _,.gap t => slots t
  | _,.full _ _ t => slots t + 1

def levels : {h : Nat} → Forest h → Nat
  | _,.empty => 0
  | _,.gap t => levels t + 1
  | _,.full _ _ t => levels t + 1

-- Only the spine is traversed. A carry wraps two roots, not their leaves.
def push : {h : Nat} → Forest h → Nat → Bank Vertex h → Forest h × Nat
  | _,.empty,i,b => (.full i b .empty,0)
  | _,.gap t,i,b => (.full i b t,0)
  | _,.full a l t,i,b =>
    let r := push t a (.fork i l b)
    (.gap r.1,r.2+1)

theorem carries (q : Forest h) (i : Nat) (b : Bank Vertex h) :
    let r := push q i b
    r.2+slots r.1 = slots q+1 := by
  induction q generalizing i with
  | empty => rfl
  | gap t _ => exact Nat.zero_add _
  | full a l t ih =>
    dsimp only [push,slots]
    rw [Nat.succ_add,ih]

def Range (F : Nat → Vertex) (i j : Nat) (b : Bank Vertex h) :=
  ∀ k, i≤k → k<j → source b k=F k

theorem join {a : Nat} {l r : Bank Vertex h}
    (p : Range F a i l) (q : Range F i j r) : Range F a j (.fork i l r) := by
  intro k x y
  unfold source
  rw [fetch]
  dsimp only
  split
  next e => exact p k x e
  next e => exact q k (Nat.le_of_not_lt e) y

inductive Fits (F : Nat → Vertex) : {h : Nat} → Forest h → Nat → Prop where
  | empty {h} : Fits F (.empty (h:=h)) 0
  | gap {h i} {t : Forest (h+1)} : 0<i → Fits F t i → Fits F (.gap t) i
  | full {h i a} {t : Forest (h+1)} {l : Bank Vertex h} :
      Fits F t a → a+2^h=i → Range F a i l → Fits F (.full a l t) i

theorem insert {q : Forest h} (u : Fits F q i) {b : Bank Vertex h}
    (p : Range F i (i+2^h) b) : Fits F (push q i b).1 (i+2^h) := by
  induction u with
  | empty => exact .full .empty rfl p
  | gap _ a _ => exact .full a rfl p
  | @full h i a t l e z r ih =>
    subst i
    apply Fits.gap (Nat.add_pos_right _ (Nat.pow_pos (by decide : 0<2)))
    have w : a+2^(h+1)=a+2^h+2^h := by rw [Nat.pow_succ,Nat.mul_two,Nat.add_assoc]
    rw [←w]
    apply ih
    rw [w]
    exact join r p

structure Done where
  height : Nat
  bank : Bank Vertex height
  forks : Nat

-- The right fringe starts entirely padded. At an empty position attach
-- padding on the right; at an occupied position attach the older block on
-- the left. Padding is shared. No original vertex is inspected.
def finish : {h : Nat} → Forest h → Nat → Nat → Bank Vertex h → Bank Vertex h → Done
  | h,.empty,_,_,r,_ => ⟨h,r,0⟩
  | _,.gap t,i,n,r,p =>
    let z := finish t i n (.fork n r p) (.fork n p p)
    ⟨z.height,z.bank,z.forks+2⟩
  | _,.full a l t,i,n,r,p =>
    let z := finish t a n (.fork i l r) (.fork n p p)
    ⟨z.height,z.bank,z.forks+2⟩

theorem sealed {q : Forest h} (u : Fits F q i) (n : Nat) {r : Bank Vertex h}
    (e : Range F i n r) (p : Bank Vertex h) :
    let z := finish q i n r p
    z.height=h+levels q ∧ z.forks=levels q*2 ∧ Range F 0 n z.bank := by
  induction u with
  | empty => exact ⟨rfl,rfl,e⟩
  | @gap h i t pos _ ih =>
    have l : Range F n n p := fun _ a b => False.elim (Nat.not_lt_of_ge a b)
    obtain ⟨a,b,c⟩ := ih (join e l) (.fork n p p)
    refine ⟨?_,?_,c⟩
    · dsimp only [finish,levels];rw [a,Nat.succ_add];rfl
    dsimp only [finish,levels];rw [b,Nat.succ_mul]
  | @full h i a t l _ _ v ih =>
    obtain ⟨x,y,z⟩ := ih (join v e) (.fork n p p)
    refine ⟨?_,?_,z⟩
    · dsimp only [finish,levels];rw [x,Nat.succ_add];rfl
    dsimp only [finish,levels];rw [y,Nat.succ_mul]

theorem bounds {q : Forest h} (u : Fits F q i) :
    i+2^h ≤ 2^(h+levels q) ∧ (0<i → 2^(h+levels q) ≤ i+i) := by
  induction u with
  | empty =>
    exact ⟨Nat.le_of_eq (Nat.zero_add _),fun v => False.elim (Nat.not_lt_zero _ v)⟩
  | @gap h i t pos _ ih =>
    rw [levels,show h+(levels t+1)=h+1+levels t from (Nat.succ_add h (levels t)).symm]
    refine ⟨Nat.le_trans (Nat.add_le_add_left ?_ _) ih.1,ih.2⟩
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.le_add_right _ _
  | @full h i a t l fit e _ ih =>
    subst i
    rw [levels,show h+(levels t+1)=h+1+levels t from (Nat.succ_add h (levels t)).symm]
    refine ⟨?_,?_⟩
    · rw [Nat.add_assoc,←Nat.mul_two,←Nat.pow_succ];exact ih.1
    intro _
    rcases Nat.eq_zero_or_pos a with z|w
    · subst a
      rw [Nat.zero_add]
      cases t with
      | empty => rw [levels,Nat.add_zero,Nat.pow_succ,Nat.mul_two];exact Nat.le_refl _
      | gap t =>
        cases fit with
        | gap p _ => exact False.elim (Nat.not_lt_zero _ p)
      | full a b t =>
        cases fit with
        | full _ eq _ =>
          have p := Nat.add_pos_right a (Nat.pow_pos (by decide : 0<2) (n:=h+1))
          rw [eq] at p
          exact False.elim (Nat.not_lt_zero _ p)
    exact Nat.le_trans (ih.2 w) (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem mono (e : i≤j) : 2^i ≤ 2^j := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step m e ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem unique (a : m<2^i) (b : 2^j≤m+m) : j≤i := by
  apply Nat.le_of_not_lt
  intro e
  have p := mono e
  rw [Nat.pow_succ,Nat.mul_two] at p
  exact Nat.not_lt_of_ge (Nat.le_trans p b) (Nat.add_lt_add a a)

theorem exact_height {q : Forest 0} (u : Fits F q (n+1)) : levels q=depth n := by
  obtain ⟨a,b⟩ := bounds u
  rw [Nat.zero_add] at a b
  obtain ⟨c,d⟩ := scale_bound n
  exact Nat.le_antisymm (unique c (b (Nat.succ_pos _))) (unique a d)
#print axioms carries
#print axioms join
#print axioms insert
#print axioms sealed
#print axioms bounds
#print axioms exact_height
end TurnFlux.Pivot.Batch.Address.Online
