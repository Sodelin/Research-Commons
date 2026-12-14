import TurnRegular
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site SameSite)
open RealTurn (Circle Sample embed)
open CircleChart (Vertex)
variable {S T P Q : Site} {i j a b c d : Bool}
variable {n : Nat} {X Y : Vertices} {u v f g : SignRow}

def Loose (n : Nat) (X : Vertices) := (∀ j, j≤n → Circle (X j)) ∧
  (∀ j, j<n → Short (X j) (X (j+1)))

def Valid (n : Nat) (X : Vertices) (f u : SignRow) :=
  ∀ j, j<n → f j ≠ f (j+1) → Side (X j) (X (j+1)) (u j)

theorem orient (h : Loose n X) (s : Transverse n X S f) : ∃ u, Valid n X f u := by
  induction n with
  | zero => exact ⟨fun _ => false,fun j e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    obtain ⟨u,t⟩ := ih ⟨fun j l => h.1 j (Nat.le_succ_of_le l),fun j l => h.2 j (Nat.lt_succ_of_lt l)⟩
      ⟨s.1,fun j l => s.2 j (Nat.le_succ_of_le l)⟩
    have r := Nat.le_refl (n+1)
    have b := Nat.le_succ n
    have q : ∃ v, f n≠f (n+1) → Side (X n) (X (n+1)) v := by
      by_cases e : f n=f (n+1)
      · exact ⟨false,fun a => False.elim (a e)⟩
      obtain ⟨v,z⟩ := crossing_sign (h.1 n b) (h.1 _ r) s.1 (h.2 n r) (s.2 _ b) (s.2 _ r) e
      exact ⟨v,fun _ => z⟩
    obtain ⟨v,z⟩ := q
    refine ⟨fun j => if j=n then v else u j,?_⟩
    intro j l
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with c|c
    · rw [c,if_pos rfl];exact z
    rw [if_neg (Nat.ne_of_lt c)]
    exact t j c

private theorem same_side (i j : Bool) : crossing i j j=0 := by cases i <;> cases j <;> rfl

theorem soft_change (s : Circle S) (t : Circle T) (p : Circle P) (q : Circle Q)
    (st : Positive S T) (h : a≠c → Side P Q i) (l : b≠d → Side P Q j)
    (x : Side S P a) (y : Side T P b) (z : Side S Q c) (w : Side T Q d) :
    crossing i a c - crossing j b d = region c d - region a b := by
  by_cases e : a=c
  · cases e
    by_cases r : b=d
    · cases r
      rw [same_side,same_side,diag,diag]
    have g := change s t p q st (l r) x y z w
    rw [same_side] at g
    rw [same_side]
    exact g
  by_cases r : b=d
  · cases r
    have g := change s t p q st (h e) x y z w
    rw [same_side] at g
    rw [same_side]
    exact g
  rw [exclusive p q (l r) (h e)]
  exact change s t p q st (h e) x y z w

theorem soft_tel (a : Loose n X) (s : Transverse n X S f) (t : Transverse n X T g)
    (r : Valid n X f u) (w : Valid n X g v) (e : Positive S T) :
    flux u f n - flux v g n = region (f n) (g n) - region (f 0) (g 0) := by
  induction n with
  | zero => rw [diag];rfl
  | succ n ih =>
    have l := Nat.le_succ n
    have z := Nat.le_refl (n+1)
    have h := ih ⟨fun i j => a.1 i (Nat.le_succ_of_le j),fun i j => a.2 i (Nat.lt_succ_of_lt j)⟩
      ⟨s.1,fun i j => s.2 i (Nat.le_succ_of_le j)⟩ ⟨t.1,fun i j => t.2 i (Nat.le_succ_of_le j)⟩
      (fun i j => r i (Nat.lt_succ_of_lt j)) (fun i j => w i (Nat.lt_succ_of_lt j))
    have p := soft_change s.1 t.1 (a.1 n l) (a.1 _ z) e (r n z) (w n z) (s.2 _ l) (t.2 _ l)
      (s.2 _ z) (t.2 _ z)
    rw [flux,flux,←subJoin,h,p,close]

theorem soft_end (a : Loose n X) (s : Transverse n X S f)
    (z : SameSite (X 0) (X n)) : f 0=f n := by
  have e : SameSite S S := ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  exact exclusive s.1 (a.1 _ (Nat.le_refl _)) (move e z (s.2 _ (Nat.zero_le _))) (s.2 _ (Nat.le_refl _))

private theorem eq_of_zero {x y : Int} (e : x-y=0) : x=y := by
  have t := congrArg (fun u => u+y) e
  dsimp only at t
  rw [Int.sub_eq_add_neg,asc,comm (-y),inverse,Int.add_zero,comm 0,Int.add_zero] at t
  exact t

private theorem soft_close (a : Loose n X) (s : Transverse n X S f) (t : Transverse n X T g)
    (r : Valid n X f u) (w : Valid n X g v)
    (z : SameSite (X 0) (X n)) (e : Side S T i) : flux u f n = flux v g n := by
  cases i
  · have h := soft_tel a t s w r e
    rw [soft_end a s z,soft_end a t z,diag] at h
    exact (eq_of_zero h).symm
  have h := soft_tel a s t r w e
  rw [soft_end a s z,soft_end a t z,diag] at h
  exact eq_of_zero h

theorem soft_bridge (a : Loose n X) (s : Circle S) (t : Circle T) :
    ∃ j, j≤n+3 ∧ ∃ h : SignRow, Transverse n X (embed (ray (n+3) j)) h ∧
      ∃ i k, Side (embed (ray (n+3) j)) S i ∧ Side (embed (ray (n+3) j)) T k := by
  have c (j : Nat) (l : j<n+3) : Circle (extend S T X j) := by
    cases j with
    | zero => exact s
    | succ j =>
      cases j with
      | zero => exact t
      | succ j => exact a.1 j (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ l)))
  obtain ⟨j,r,z,h,q⟩ := avoid _ _ c
  refine ⟨j,r,fun i => h (i+2),⟨z,fun i l => q (i+2) ?_⟩,h 0,h 1,q _ ?_,q _ ?_⟩
  · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ l))
  · exact Nat.zero_lt_succ _
  exact Nat.succ_le_succ (Nat.zero_lt_succ _)


theorem soft_independent (a : Loose n X) (s : Transverse n X S f) (t : Transverse n X T g)
    (r : Valid n X f u) (w : Valid n X g v)
    (z : SameSite (X 0) (X n)) : flux u f n = flux v g n := by
  obtain ⟨_,_,_,h,_,_,x,y⟩ := soft_bridge a s.1 t.1
  obtain ⟨_,o⟩ := orient a h
  exact (soft_close a h s o r z x).symm.trans (soft_close a h t o w z y)

def SoftCount (n : Nat) (X : Vertices) (z : Int) :=
  Loose n X ∧ ∃ S f u, Transverse n X S f ∧ Valid n X f u ∧ flux u f n=z

theorem soft_unique {x y : Int} (a : SoftCount n X x) (b : SoftCount n Y y)
    (z : SameSite (X 0) (X n)) (e : Alike n X Y) : x=y := by
  obtain ⟨a,S,f,u,s,r,rfl⟩ := a
  obtain ⟨_,T,g,v,t,w,rfl⟩ := b
  have l (j : Nat) (o : j≤n) : SameSite (Y j) (X j) := by
    obtain ⟨x,y⟩ := e j o
    exact ⟨fun p => ⟨(x p).1.symm,(x p).2.symm⟩,fun p => ⟨(y p).1.symm,(y p).2.symm⟩⟩
  have ref : SameSite T T := ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  exact soft_independent a s (T:=T) (g:=g) ⟨t.1,fun i j => move ref (l i j) (t.2 _ j)⟩
    r (fun i j h => move (l i (Nat.le_of_lt j)) (l _ j) (w _ j h)) z

theorem embeds {z : Int} (a : Count n X z) : SoftCount n X z := by
  obtain ⟨u,S,f,t,p,rfl⟩ := a
  refine ⟨⟨t.1,?_⟩,S,f,u,p,fun j l _ => t.2 j l,rfl⟩
  intro i h
  have k := t.2 i h
  cases d : u i
  · rw [d] at k; exact .inl (.inr k)
  rw [d] at k; exact .inl (.inl k)

#print axioms orient
#print axioms soft_change
#print axioms soft_tel
#print axioms soft_end
#print axioms soft_bridge
#print axioms soft_independent
#print axioms soft_unique
#print axioms embeds
end TurnFlux
