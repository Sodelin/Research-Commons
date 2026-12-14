prelude
import Init

namespace RankFreePlan

universe u v w

structure System (S : Type u) (W : S → Type v) where
  Move : S → S → Type w
  seed : (s : S) → Option (W s)
  rows : (s : S) → List (Sigma (Move s))
  lift : {s t : S} → Move s t → W t → W s

variable {S : Type u} {W : S → Type v} (P : System.{u, v, w} S W)

inductive Trace : S → Type (max u v w)
  | seed {s} (w : W s) : P.seed s = some w → Trace s
  | step {s} (e : Sigma (P.Move s)) : e ∈ P.rows s → Trace e.1 → Trace s

def Trace.run {s} : Trace P s → W s
  | .seed w _ => w
  | .step e _ later => P.lift e.2 (Trace.run later)

def scan {s : S} (a : (t : S) → Option (Trace P t)) :
    (es : List (Sigma (P.Move s))) → (∀ e ∈ es, e ∈ P.rows s) →
      Option (Trace P s)
  | [], _ => none
  | e :: es, h =>
    match a e.1 with
    | some v => some (.step e (h e (.head es)) v)
    | none => scan a es (fun f hf => h f (.tail e hf))

def advance (a : (s : S) → Option (Trace P s)) (s : S) :
    Option (Trace P s) :=
  match a s with
  | some v => some v
  | none => scan P a (P.rows s) (fun _ h => h)

def tab : Nat → (s : S) → Option (Trace P s)
  | 0, s =>
    match h : P.seed s with
    | none => none
    | some w => some (.seed w h)
  | n+1, s => advance P (tab n) s

def read (n : Nat) (s : S) : Option (W s) := (tab P n s).map (Trace.run P)

def SetAt (n : Nat) (s : S) : Prop := ∃ t, tab P n s = some t

theorem scan_support {s : S} {a : (t : S) → Option (Trace P t)}
    {es : List (Sigma (P.Move s))} (h : ∀ e ∈ es, e ∈ P.rows s)
    {e : Sigma (P.Move s)} (he : e ∈ es) (ready : ∃ t, a e.1 = some t) :
    ∃ t, scan P a es h = some t := by
  induction es with
  | nil => cases he
  | cons f fs ih =>
    cases hf : a f.1 with
    | some v =>
      simp [scan, hf]
    | none =>
      have he' : e ∈ fs := by
        rcases List.mem_cons.mp he with hh | ht
        · subst e
          obtain ⟨v, hv⟩ := ready
          rw [hf] at hv
          contradiction
        · exact ht
      simpa [scan, hf] using ih (fun g hg => h g (.tail f hg)) he'

theorem persist {n : Nat} {s : S} (h : SetAt P n s) : SetAt P (n+1) s := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v, by simp [tab, advance, hv]⟩

theorem propagate {n : Nat} {s : S} {e : Sigma (P.Move s)}
    (he : e ∈ P.rows s) (ready : SetAt P n e.1) : SetAt P (n+1) s := by
  unfold SetAt
  simp only [tab, advance]
  cases h : tab P n s with
  | none => exact scan_support P (fun _ h => h) he ready
  | some v => exact ⟨v,rfl⟩

theorem seed_at {n : Nat} {s : S} {w : W s} (h : P.seed s = some w) :
    SetAt P n s := by
  induction n with
  | zero =>
    unfold SetAt
    simp only [tab]
    split
    · rename_i hnone
      rw [h] at hnone
      contradiction
    · exact ⟨_, rfl⟩
  | succ n ih => exact persist P ih

theorem stable_complete {n : Nat}
    (stable : ∀ s, SetAt P (n+1) s → SetAt P n s) {s : S} (t : Trace P s) :
    SetAt P n s := by
  induction t with
  | seed _ h => exact seed_at P h
  | step _ he _ ih => exact stable _ (propagate P he ih)

theorem stable_iff {n : Nat}
    (stable : ∀ s, SetAt P (n+1) s → SetAt P n s) (s : S) :
    (∃ w, read P n s = some w) ↔ Nonempty (Trace P s) := by
  constructor
  · intro h
    cases ht : tab P n s with
    | none => simp [read, ht] at h
    | some t => exact ⟨t⟩
  · rintro ⟨t⟩
    obtain ⟨u,hu⟩ := stable_complete P stable t
    exact ⟨Trace.run P u, by simp [read, hu]⟩

end RankFreePlan

#print axioms RankFreePlan.Trace.run
#print axioms RankFreePlan.propagate
#print axioms RankFreePlan.stable_complete
#print axioms RankFreePlan.stable_iff

namespace RankFreePlan

universe u v w

variable {S : Type u} {W : S → Type v} (P : System.{u,v,w} S W)

def flag (n : Nat) (s : S) : Bool := (tab P n s).isSome

theorem flag_iff (n : Nat) (s : S) : flag P n s = true ↔ SetAt P n s := by
  unfold flag SetAt
  cases h : tab P n s <;> simp [h]

def countOn (a : S → Bool) : List S → Nat
  | [] => 0
  | s :: ss => (if a s then 1 else 0) + countOn a ss

theorem countOn_le (a : S → Bool) (ss : List S) : countOn a ss ≤ ss.length := by
  induction ss with
  | nil => simp [countOn]
  | cons s ss ih =>
    cases h : a s <;> simp [countOn,h] <;> omega

theorem count_monotone {a b : S → Bool}
    (h : ∀ s, a s = true → b s = true) (ss : List S) :
    countOn a ss ≤ countOn b ss := by
  induction ss with
  | nil => simp [countOn]
  | cons s ss ih =>
    cases ha : a s <;> cases hb : b s <;> simp [countOn,ha,hb] <;> try omega
    exact Bool.noConfusion ((h s ha).symm.trans hb)

theorem stable_or_count_gain {a b : S → Bool}
    (h : ∀ s, a s = true → b s = true) (ss : List S) :
    (∀ s ∈ ss, b s = true → a s = true) ∨ countOn a ss < countOn b ss := by
  induction ss with
  | nil => exact Or.inl (fun _ bad => by cases bad)
  | cons s ss ih =>
    have fixed (eq : a s = b s) :
        (∀ t ∈ s :: ss, b t = true → a t = true) ∨
          countOn a (s :: ss) < countOn b (s :: ss) := by
      rcases ih with tail | gain
      · exact Or.inl (fun t ht ht' => by
          rcases List.mem_cons.mp ht with e | e
          · subst t; exact eq.trans ht'
          · exact tail t e ht')
      · exact Or.inr (by simp [countOn,eq,gain])
    cases ha : a s
    · cases hb : b s
      · exact fixed (ha.trans hb.symm)
      · right
        have le := count_monotone h ss
        simp [countOn,ha,hb]
        omega
    · exact fixed (ha.trans (h s ha).symm)

def stable (n : Nat) : Prop := ∀ s, SetAt P (n+1) s → SetAt P n s

theorem bounded_stable (ss : List S) (covers : ∀ s, s ∈ ss) {n f : Nat}
    (room : ss.length < countOn (flag P n) ss + f) :
    ∃ j, n ≤ j ∧ j < n+f ∧ stable P j := by
  induction f generalizing n with
  | zero =>
    have h := countOn_le (flag P n) ss
    exact False.elim ((Nat.not_lt_of_ge h) (by simpa using room))
  | succ f ih =>
    have mono : ∀ s, flag P n s = true → flag P (n+1) s = true :=
      fun s h => (flag_iff P (n+1) s).2 (persist P ((flag_iff P n s).1 h))
    rcases stable_or_count_gain mono ss with same | gain
    · refine ⟨n, Nat.le_refl _, by omega, ?_⟩
      exact fun s h => (flag_iff P n s).1
        (same s (covers s) ((flag_iff P (n+1) s).2 h))
    · obtain ⟨j,lo,hi,hj⟩ := ih (n := n+1) (by omega)
      exact ⟨j,by omega,by omega,hj⟩

theorem persist_le {n m : Nat} {s : S} (hm : n ≤ m) (h : SetAt P n s) :
    SetAt P m s := by
  induction hm with
  | refl => exact h
  | step _ ih => exact persist P ih

theorem finite_table_iff (ss : List S) (covers : ∀ s, s ∈ ss) (s : S) :
    (∃ w, read P ss.length s = some w) ↔ Nonempty (Trace P s) := by
  constructor
  · intro h
    cases ht : tab P ss.length s with
    | none => simp [read, ht] at h
    | some t => exact ⟨t⟩
  · rintro ⟨t⟩
    obtain ⟨j,_,hj,stable⟩ := bounded_stable P ss covers (n:=0) (f:=ss.length+1) (by omega)
    have valid := persist_le P (n:=j) (m:=ss.length) (by omega) (stable_complete P stable t)
    obtain ⟨u,hu⟩ := valid
    exact ⟨Trace.run P u, by simp [read, hu]⟩

end RankFreePlan

#print axioms RankFreePlan.bounded_stable
#print axioms RankFreePlan.finite_table_iff

namespace RankFreePlan

universe u v w
variable {S : Type u} {W : S → Type v} (P : System.{u,v,w} S W)

theorem stable_complete_rec {n : Nat}
    (stable : ∀ s, SetAt P (n+1) s → SetAt P n s) {s : S} (t : Trace P s) :
      SetAt P n s :=
  Trace.rec (motive := fun i _ => SetAt P n i)
    (fun {_} _ h => seed_at P h)
    (fun {i} _ he _ ih => stable i (propagate P he ih)) t

noncomputable def Trace.run_rec {s : S} (t : Trace P s) : W s :=
  Trace.rec (motive := fun i _ => W i)
    (fun {_} w _ => w)
    (fun {_} e _ _ ih => P.lift e.2 ih) t

theorem Trace.run_agrees {s : S} (t : Trace P s) : Trace.run P t = Trace.run_rec P t :=
  Trace.rec (motive := fun _ s => Trace.run P s = Trace.run_rec P s)
    (fun {_} _ _ => rfl)
    (fun {_} e _ _ ih => congrArg (P.lift e.2) ih) t

end RankFreePlan

#print RankFreePlan.stable_complete
#print RankFreePlan.stable_complete_rec
#print axioms RankFreePlan.stable_complete_rec
#print axioms RankFreePlan.Trace.run_rec
#print axioms RankFreePlan.Trace.run_agrees
#print axioms RankFreePlan.tab.eq_1
#print axioms RankFreePlan.tab.eq_2
#print axioms RankFreePlan.scan.eq_1
#print axioms RankFreePlan.scan.eq_2
#check @RankFreePlan.scan.eq_2
#print RankFreePlan.tab.eq_1

namespace RankFreePlan

universe u v w
variable {S : Type u} {W : S → Type v} (P : System.{u,v,w} S W)

theorem scan_support_core {s : S} {a : (t : S) → Option (Trace P t)}
    {es : List (Sigma (P.Move s))} (h : ∀ e ∈ es, e ∈ P.rows s)
    {e : Sigma (P.Move s)} (he : e ∈ es) (ready : ∃ t, a e.1 = some t) :
    ∃ t, scan P a es h = some t := by
  induction es with
  | nil => cases he
  | cons f fs ih =>
    cases hf : a f.1 with
    | some v =>
      exact ⟨.step f (h f (.head fs)) v, by rw [scan.eq_2, hf]⟩
    | none =>
      have he' : e ∈ fs := by
        cases he with
        | head =>
          obtain ⟨v,hv⟩ := ready
          exact False.elim (Option.noConfusion (hf.symm.trans hv))
        | tail _ hmem => exact hmem
      obtain ⟨t,ht⟩ := ih (fun g hg => h g (.tail f hg)) he'
      exact ⟨t, by rw [scan.eq_2, hf, ht]⟩

theorem persist_core {n : Nat} {s : S} (h : SetAt P n s) : SetAt P (n+1) s := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v, by rw [tab.eq_2]; unfold advance; rw [hv]⟩

theorem propagate_core {n : Nat} {s : S} {e : Sigma (P.Move s)}
    (he : e ∈ P.rows s) (ready : SetAt P n e.1) : SetAt P (n+1) s := by
  unfold SetAt
  rw [tab.eq_2]
  unfold advance
  cases h : tab P n s with
  | none => exact scan_support_core P (fun _ h => h) he ready
  | some v => exact ⟨v,rfl⟩

theorem seed_at_core {n : Nat} {s : S} {w : W s} (h : P.seed s = some w) :
    SetAt P n s :=
  Nat.rec (motive := fun j => SetAt P j s)
    (by
      change ∃ t, tab P 0 s = some t
      rw [tab.eq_1]
      split
      · rename_i hnone
        exact False.elim (Option.noConfusion (hnone.symm.trans h))
      · exact ⟨_, rfl⟩)
    (fun _ ih => persist_core P ih)
    n

theorem stable_complete_core {n : Nat}
    (stable : ∀ s, SetAt P (n+1) s → SetAt P n s) {s : S} (t : Trace P s) :
      SetAt P n s :=
  Trace.rec (motive := fun i _ => SetAt P n i)
    (fun {_} _ h => seed_at_core P h)
    (fun {i} _ he _ ih => stable i (propagate_core P he ih)) t

end RankFreePlan

#print axioms RankFreePlan.scan_support_core
#print axioms RankFreePlan.persist_core
#print axioms RankFreePlan.propagate_core
#print axioms RankFreePlan.seed_at_core
#print axioms RankFreePlan.stable_complete_core
