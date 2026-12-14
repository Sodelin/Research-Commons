import TurnStream
set_option autoImplicit false
namespace TurnFlux.HardBank
variable {m s n i j : Nat}
-- A dynamic row holds count eligible positive labels and a bad label 0.
-- On the last successful query, retain the last valid label only.
structure Row (m : Nat) where
  count : Nat
  val : Nat → Nat
  ok : ∀ i, i<count → 0<val i ∧ val i≤m
  inj : ∀ i j, i<count → j<count → val i=val j → i=j
  head : 0<val 0 ∧ val 0≤m

def allowed (p : Row m) (x : Nat) : Prop :=
  x=p.val 0 ∨ (0<p.count ∧ (x=0 ∨ ∃ i, i<p.count ∧ x=p.val i))

def initial (h : 0<m) : Row m :=
  ⟨m,Nat.succ,fun _ q => ⟨Nat.succ_pos _,q⟩,fun _ _ _ _ e => Nat.succ.inj e,⟨Nat.succ_pos _,h⟩⟩

def toss (p : Row m) (q : Nat) (i : Nat) := if p.val (i+1)=q then 0 else i+1

theorem fresh (p : Row m) (q : Nat) (hi : i+1<p.count) : p.val (toss p q i)≠q := by
  unfold toss
  split
  next g =>
    intro e
    have w := p.inj 0 (i+1) (Nat.lt_trans (Nat.succ_pos _) hi) hi (e.trans g.symm)
    exact Nat.noConfusion w
  exact id ‹_›

theorem separate (p : Row m) (q : Nat) (hi : i+1<p.count) (hj : j+1<p.count)
    (e : toss p q i=toss p q j) : i=j := by
  unfold toss at e
  split at e <;> split at e
  next g f => exact Nat.succ.inj (p.inj _ _ hi hj (g.trans f.symm))
  · contradiction
  · contradiction
  exact Nat.succ.inj e

theorem thin (p : Row m) (q : Nat) (v : 0<q) :
    ∃ r : Row m, p.count≤r.count+1 ∧
      (∀ x, allowed r x → allowed p x) ∧
      (∀ x y, allowed r x → allowed r y → (x=q ↔ y=q)) := by
  by_cases g : 1<p.count
  · obtain ⟨t,l⟩ : ∃ t, p.count=t+1 := by
      cases e : p.count with
      | zero => rw [e] at g; exact False.elim (Nat.not_lt_zero _ g)
      | succ t => exact ⟨t,rfl⟩
    have w : 0<t := by rw [l] at g; exact Nat.lt_of_succ_lt_succ g
    have d (i : Nat) (u : i<t) : i+1<p.count := l.symm ▸ Nat.succ_lt_succ u
    have b (i : Nat) (u : i<t) : toss p q i<p.count := by
      unfold toss
      split
      · exact Nat.lt_trans (Nat.succ_pos _) g
      exact d i u
    let r : Row m := ⟨t,fun i => p.val (toss p q i),
      fun i u => p.ok _ (b i u),
      fun i j u h e => separate p q (d i u) (d j h) (p.inj _ _ (b i u) (b j h) e),
      p.ok _ (b 0 w)⟩
    have both (x : Nat) (h : allowed r x) : allowed p x ∧ x≠q := by
      have z : 0<p.count := Nat.lt_trans (Nat.succ_pos _) g
      rcases h with a|⟨_,a|⟨i,u,a⟩⟩
      · exact ⟨.inr ⟨z,.inr ⟨_,b 0 w,a⟩⟩,a.symm ▸ fresh p q (d 0 w)⟩
      · exact ⟨.inr ⟨z,.inl a⟩,fun e => Nat.ne_of_gt v (e.symm.trans a)⟩
      exact ⟨.inr ⟨z,.inr ⟨_,b i u,a⟩⟩,a.symm ▸ fresh p q (d i u)⟩
    exact ⟨r,Nat.le_of_eq l,fun x h => (both x h).1,fun x y h u =>
      ⟨fun z => False.elim ((both x h).2 z),fun z => False.elim ((both y u).2 z)⟩⟩
  let r : Row m := ⟨0,p.val,fun _ u => False.elim (Nat.not_lt_zero _ u),
    fun _ _ u => False.elim (Nat.not_lt_zero _ u),p.head⟩
  have fixed (x : Nat) (e : allowed r x) : x=p.val 0 :=
    e.elim id (fun h => False.elim (Nat.not_lt_zero _ h.1))
  refine ⟨r,Nat.le_of_not_gt g,fun x h => .inl (fixed x h),?_⟩
  intro x y h u
  rw [fixed x h,fixed y u]
#print axioms thin

abbrev World := Nat → Nat
abbrev Pool (m : Nat) := Nat → Row m
def Fits (P : Pool m) (x : World) := ∀ i, allowed (P i) (x i)
def Good (s : Nat) (x : World) := ∀ i, i<s → 0<x i

def mass (P : Pool m) : Nat → Nat
 | 0 => 0
 | n+1 => mass P n + (P n).count

theorem drop (P : Pool m) (r : Row m) (q : Nat) (e : (P q).count≤r.count+1) (s : Nat) :
    mass P s≤mass (fun i => if i=q then r else P i) s+1 := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    rw [mass,mass]
    by_cases h : s=q
    · subst s
      have eq (n : Nat) (l : n≤q) : mass (fun i => if i=q then r else P i) n=mass P n := by
        induction n with
        | zero => rfl
        | succ n y =>
          rw [mass,mass,y (Nat.le_of_lt l),if_neg (Nat.ne_of_lt l)]
      rw [if_pos rfl,eq q (Nat.le_refl _)]
      exact Nat.add_le_add_left e _
    rw [if_neg h,Nat.add_right_comm _ (P s).count 1]
    exact Nat.add_le_add_right ih _

theorem ambiguity (P : Pool m) (h : 0<mass P s) :
    ∃ x y, Fits P x ∧ Fits P y ∧ Good s x ∧ ¬ Good s y := by
  have point (n : Nat) (v : 0<mass P n) : ∃ i, i<n ∧ 0<(P i).count := by
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero _ v)
    | succ n ih =>
      by_cases g : 0<(P n).count
      · exact ⟨n,Nat.lt_succ_self _,g⟩
      rw [mass,Nat.eq_zero_of_not_pos g] at v
      obtain ⟨i,u,d⟩ := ih v
      exact ⟨i,Nat.lt_succ_of_lt u,d⟩
  obtain ⟨i,u,d⟩ := point s h
  refine ⟨fun j => (P j).val 0,fun j => if j=i then 0 else (P j).val 0,
    fun _ => .inl rfl,?_,fun j _ => (P j).head.1,?_⟩
  · intro j
    dsimp only
    split
    next e => subst j; exact .inr ⟨d,.inl rfl⟩
    exact .inl rfl
  intro g
  have v := g i u
  dsimp only at v
  rw [if_pos rfl] at v
  exact Nat.not_lt_zero _ v

-- Queries are constant or test a single positive label at a single address.
def Simple (f : World → Bool) :=
  (∀ x y, f x=f y) ∨ ∃ i q : Nat, 0<q ∧ ∀ x y : World, (x i=q ↔ y i=q) → f x=f y

inductive Test : Nat → (World → Bool) → Prop where
 | done {b : Bool} {n : Nat} : Test n (fun _ => b)
 | ask {n : Nat} {f : World → Bool} {g : Bool → World → Bool} :
   Simple f → (∀ b, Test n (g b)) → Test (n+1) (fun x => g (f x) x)

theorem lower {f : World → Bool} (h : Test n f) (P : Pool m)
    (ok : ∀ x, Fits P x → (f x=true ↔ Good s x)) : mass P s≤n := by
  induction h generalizing P with
  | done =>
    by_cases g : 0<mass P s
    · obtain ⟨x,y,a,b,c,d⟩ := ambiguity P g
      exact False.elim (d ((ok y b).mp ((ok x a).mpr c)))
    rw [Nat.eq_zero_of_not_pos g]
    exact Nat.zero_le _
  | @ask n f t simple _ ih =>
    rcases simple with c|⟨i,q,v,l⟩
    · apply Nat.le_succ_of_le (ih (f (fun _ => 0)) P ?_)
      intro x u
      rw [c (fun _ => 0) x]
      exact ok x u
    obtain ⟨r,e,u,p⟩ := thin (P i) q v
    let Q : Pool m := fun j => if j=i then r else P j
    let y : World := fun j => (Q j).val 0
    apply Nat.le_trans (drop P r i e s)
    apply Nat.succ_le_succ (ih (f y) Q ?_)
    intro x a
    have h1 : allowed r (x i) := by
      have d := a i
      unfold Q at d
      rw [if_pos rfl] at d
      exact d
    have h2 : allowed r (y i) := by
      unfold y Q
      rw [if_pos rfl]
      exact .inl rfl
    rw [l y x (p _ _ h2 h1)]
    apply ok
    intro j
    have d := a j
    unfold Q at d
    split at d
    next w => subst j; exact u _ d
    exact d
#print axioms drop
#print axioms ambiguity
#print axioms lower

theorem hard {f : World → Bool} (h : Test n f) (hm : 0<m)
    (ok : ∀ x, (∀ i, x i≤m) → (f x=true ↔ Good s x)) : m*s≤n := by
  have z (j : Nat) : mass (fun _ => initial hm) j=m*j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [mass,ih];rfl
  rw [←z]
  apply lower h
  intro x a
  apply ok
  intro i
  rcases a i with e|⟨_,e|⟨j,u,e⟩⟩
  · rw [e];exact hm
  · rw [e];exact Nat.zero_le _
  rw [e];exact u
#print axioms hard
end TurnFlux.HardBank

