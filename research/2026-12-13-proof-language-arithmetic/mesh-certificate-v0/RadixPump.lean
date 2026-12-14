import RadixWords
set_option autoImplicit false
namespace FreeProofAction.RadixPhase
open ActionPrimes
open BinaryPhase (Strict strict_ne strict_trans)
variable {R : Body}

def rep (w r : List (Letter R)) : Nat → List (Letter R)
  | 0 => r
  | n+1 => w ++ rep w r n

-- A reversible phase update on a finite orbit has no preperiod.
theorem returns (lead : Lead R) {d : Body} (hp : Irreducible (.app d)) (cop : ¬ FactorsInto (.app d) (base R))
    (w r : List (Letter R)) (h : w ≠ []) :
    ∃ s, Strict (value lead r) (value lead s) ∧ state d (value lead s) = state d (value lead r) ∧
      ∀ (A : Type) (f : Letter R → A → A) (a : A),
      run f a (w ++ r) = run f a r → run f a s = run f a r := by
  let phase := fun i => state d (value lead (rep w r i))
  obtain ⟨i,j,l,_,e⟩ := PrimeOrbit.pigeon (rank (.app d)) (fun i => (index (phase i)).val)
    (fun _ _ => Fin.isLt _)
  have eq : phase i = phase j :=
    ((size d).2 _).symm.trans ((congrArg (place d) (Fin.ext e)).trans ((size d).2 _))
  have cancel (m n : Nat) (lt : m < n) (q : phase m = phase n) :
      ∃ k, phase (k+1) = phase 0 := by
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ n => exact ⟨n,q.symm⟩
    | succ m ih =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ n =>
        apply ih n (Nat.lt_of_succ_lt_succ lt)
        unfold phase value at q
        rw [rep,rep,append,append] at q
        exact (block hp cop w).mp q
  obtain ⟨k,g⟩ := cancel i j l eq
  refine ⟨rep w r (k+1),?_,g,?_⟩
  · clear g
    induction k with
    | zero => exact grows lead w r h
    | succ k ih => exact strict_trans ih (grows lead w (rep w r (k+1)) h)
  intro A f a t
  rw [append] at t
  suffices all : ∀ n, run f a (rep w r n) = run f a r from all _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,append,ih,t]

def rest : List (Letter R) → Nat → List (Letter R)
  | w,0 => w
  | [],_+1 => []
  | _::w,i+1 => rest w i

theorem split_word (w : List (Letter R)) {i j : Nat} (lt : i<j) (bd : j≤w.length) :
    ∃ z k, k ≠ [] ∧ w = z ++ rest w i ∧ rest w i = k ++ rest w j := by
  induction i generalizing w j with
  | zero =>
    have cut (v : List (Letter R)) (m : Nat) (h : m ≤ v.length) : ∃ y, v = y ++ rest v m := by
      induction m generalizing v with
      | zero => cases v <;> exact ⟨[],rfl⟩
      | succ m ih =>
        cases v with
        | nil => exact False.elim (Nat.not_succ_le_zero _ h)
        | cons a v =>
          obtain ⟨y,e⟩ := ih v (Nat.le_of_succ_le_succ h)
          exact ⟨a::y,congrArg (List.cons a) e⟩
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ j =>
      cases w with
      | nil => exact False.elim (Nat.not_succ_le_zero _ bd)
      | cons a w =>
        obtain ⟨y,e⟩ := cut w j (Nat.le_of_succ_le_succ bd)
        exact ⟨[],a::y,(fun q=>nomatch q),rfl,congrArg (List.cons a) e⟩
  | succ i ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ j =>
      cases w with
      | nil => exact False.elim (Nat.not_succ_le_zero _ bd)
      | cons a w =>
        obtain ⟨z,k,h,e,r⟩ := ih w (Nat.lt_of_succ_lt_succ lt) (Nat.le_of_succ_le_succ bd)
        exact ⟨a::z,k,h,congrArg (List.cons a) e,r⟩

variable {A : Type} {n : Nat}

theorem pump (lead : Lead R) (f : Letter R → A → A) (a : A) (code : A → Fin n)
    (faithful : ∀ s t, code s = code t → s=t) (w : List (Letter R))
    (h : n ≤ w.length) {d : Body} (hp : Irreducible (.app d))
    (cop : ¬FactorsInto (.app d) (base R)) :
    ∃ v, Strict (value lead w) (value lead v) ∧ state d (value lead v) = state d (value lead w) ∧
      run f a v = run f a w := by
  obtain ⟨i,j,l,m,e⟩ := PrimeOrbit.pigeon n (fun i => (code (run f a (rest w i))).val)
    (fun _ _ => Fin.isLt _)
  have eq : run f a (rest w i) = run f a (rest w j) := faithful _ _ (Fin.ext e)
  obtain ⟨z,k,ne,r,g⟩ := split_word w l (Nat.le_trans m h)
  rw [g] at eq
  -- Grow from the already looped prefix, so the new full word is strictly larger.
  have idemp : run f a (k ++ rest w i) = run f a (rest w i) := by
    rw [append]
    have e1 : run f a (rest w i) = run f a (rest w j) := by rw [g,eq]
    rw [e1,← append,eq]
  obtain ⟨v,hv,pv,rv⟩ := returns lead hp cop k (rest w i) ne
  refine ⟨z ++ v,?_,?_,?_⟩
  · conv => lhs; rw [r]
    unfold value
    rw [append,append]
    exact lift_strict hv z
  · have aux : state d (value lead (z ++ v)) = state d (value lead (z ++ rest w i)) := by
      unfold value
      rw [append,append]
      exact (block hp cop z).mpr pv
    exact aux.trans (congrArg (fun q=>state d (value lead q)) r.symm)
  · have aux : run f a (z ++ v) = run f a (z ++ rest w i) := by
      rw [append,append,rv A f a idemp]
    exact aux.trans (congrArg (run f a) r.symm)


#print axioms returns
#print axioms split_word
#print axioms pump
end FreeProofAction.RadixPhase
