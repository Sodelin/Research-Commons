import BinaryLoop
set_option autoImplicit false
namespace FreeProofAction.BinaryPhase
open ActionPrimes

def cap : Nat → Body
  | 0 => unit
  | n+1 => digit true (cap n)

theorem small (w : List Bool) (n : Nat) (h : w.length ≤ n) : PrefixLE (value w) (cap n) := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact prefix_refl _
    | cons b w => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    have hex (b : Bool) (a : Body) (g : PrefixLE a (cap n)) :
        PrefixLE (digit b a) (cap (n+1)) := by
      obtain ⟨t,k⟩ := g
      apply prefix_trans_body (b:=digit b (cap n))
      · exact ⟨substituteArrow double t,(shift _ _ _).trans (congrArg (digit b) k)⟩
      · cases b with
        | false => exact prefix_app_right (prefix_refl _)
        | true => exact prefix_refl _
    cases w with
    | nil => exact ⟨substituteArrow double (cap n),rfl⟩
    | cons b w => exact hex b _ (ih w (Nat.le_of_succ_le_succ h))

theorem large (n : Nat) (b : Body) :
    ∃ w d, value w = .app d ∧ Irreducible (.app d) ∧ ¬ FactorsInto (.app d) double ∧
      PrefixLE b (value w) ∧ n ≤ w.length := by
  let c := splice double (splice b (cap n))
  obtain ⟨p,r,hp,e⟩ := body_primes_unbounded c
  cases p with
  | x => exact False.elim (hp.1 rfl)
  | app d =>
    obtain ⟨w,k⟩ := represents d
    have pc : PrefixLE c (.app d) := ⟨_,e⟩
    have back : ¬PrefixLE (.app d) c :=
      fun t => strict_ne (u:=c) (v:=.app d) ⟨_,e⟩ (prefix_antisymm pc t)
    have mid : PrefixLE (splice b (cap n)) c := ⟨double,splice_comm ..⟩
    refine ⟨w,d,k,hp,?_,?_,?_⟩
    · intro fac
      exact back (prefix_trans_body (factor_prefix_of_nonzero fac (fun t=>nomatch t))
        ⟨splice b (cap n),rfl⟩)
    · rw [k]
      exact prefix_trans_body ⟨cap n,rfl⟩ (prefix_trans_body mid pc)
    · rcases Nat.le_total n w.length with q | q
      · exact q
      have l := small w n q
      rw [k] at l
      exact False.elim (back (prefix_trans_body l (prefix_trans_body ⟨b,splice_comm ..⟩ mid)))

def rest : List Bool → Nat → List Bool
  | w,0 => w
  | [],_+1 => []
  | _::w,i+1 => rest w i

theorem split_word (w : List Bool) {i j : Nat} (lt : i<j) (bd : j≤w.length) :
    ∃ z k, k ≠ [] ∧ w = z ++ rest w i ∧ rest w i = k ++ rest w j := by
  induction i generalizing w j with
  | zero =>
    have cut (v : List Bool) (m : Nat) (h : m ≤ v.length) : ∃ y, v = y ++ rest v m := by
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

theorem pump (f : Bool → A → A) (a : A) (code : A → Fin n)
    (faithful : ∀ s t, code s = code t → s=t) (w : List Bool)
    (h : n ≤ w.length) {d : Body} (hp : Irreducible (.app d))
    (odd : ¬FactorsInto (.app d) double) :
    ∃ v, Strict (value w) (value v) ∧ state d (value v) = state d (value w) ∧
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
  obtain ⟨v,hv,pv,rv⟩ := returns hp odd k (rest w i) ne
  refine ⟨z ++ v,?_,?_,?_⟩
  · conv => lhs; rw [r]
    unfold value
    rw [append,append]
    exact lift_strict hv z
  · have aux : state d (value (z ++ v)) = state d (value (z ++ rest w i)) := by
      unfold value
      rw [append,append]
      exact (block hp odd z).mpr pv
    exact aux.trans (congrArg (fun q=>state d (value q)) r.symm)
  · have aux : run f a (z ++ v) = run f a (z ++ rest w i) := by
      rw [append,append,rv A f a idemp]
    exact aux.trans (congrArg (run f a) r.symm)

-- Both words have the same implicit leading one. The initial state a is
-- unrestricted, hence in particular can be the state after reading that bit.
theorem beyond (f : Bool → A → A) (a : A) (code : A → Fin n)
    (faithful : ∀ s t, code s = code t → s=t) (b : Body) :
    ∃ w v, PrefixLE b (value w) ∧ Strict (value w) (value v) ∧
      Atom (value w) ∧ FactorsInto (value w) (value v) ∧ ¬Atom (value v) ∧
      run f a v = run f a w := by
  obtain ⟨w,d,k,hp,odd,bw,len⟩ := large n b
  obtain ⟨v,gt,q,r⟩ := pump f a code faithful w len hp odd
  have p : Irreducible (value w) := k.symm ▸ hp
  have fac : FactorsInto (value w) (value v) := by
    rw [k]
    apply (entails_iff _ _).mp
    apply (observe _ _).mp
    rw [q,k]
    exact (observe _ _).mpr (propagate (factors_refl_body _))
  refine ⟨w,v,bw,gt,(prime _).mpr p,fac,?_,r⟩
  intro z
  exact strict_ne gt ((((prime _).mp z).2.2 _ fac).resolve_left p.2.1)

theorem impossible (f : Bool → A → A) (a : A) (code : A → Fin n)
    (faithful : ∀ s t, code s = code t → s=t) (P : A → Prop) (b : Body) :
    ¬∀ w, PrefixLE b (value w) → (P (run f a w) ↔ Atom (value w)) := by
  intro c
  obtain ⟨w,v,bw,⟨t,h⟩,p,_,q,r⟩ := beyond f a code faithful b
  apply q
  apply (c v (prefix_trans_body bw ⟨.app t,h⟩)).mp
  rw [r]
  exact (c w bw).mpr p

#print axioms small
#print axioms large
#print axioms split_word
#print axioms pump
#print axioms beyond
#print axioms impossible
end FreeProofAction.BinaryPhase
