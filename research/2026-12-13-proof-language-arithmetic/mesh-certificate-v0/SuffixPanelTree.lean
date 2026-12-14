import SuffixPanelRead
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Every tight panel has a rooted one-bit adjacency tree. Erasing the
   unique shortest acceptance is always a valid but *different* row.
   Erasing any other positive bit is detectable. -/
namespace FreeProofAction.SuffixPanel
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open SuffixWitness (Accept)
open RadixPhase (Letter)
open SuffixCount (count)
variable {r d : Body} {j k : Nat}
variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (sep : Separates s p) (tight : count r d 0 j=k+1)

def erase (b : Fin k → Bool) (u v : Fin k) : Bool := if v=u then false else b v

theorem erase_yes (a : Label r d j) (u v : Fin k) :
    erase (bits s p a) u v=true ↔ v≠u ∧ Accept s a (p v) := by
  unfold erase
  split
  · next e => exact ⟨fun h=>(nomatch h),fun h=>False.elim (h.1 e)⟩
  · next e => exact ⟨fun h=>⟨e,(positive ..).mp h⟩,fun h=>(positive ..).mpr h.2⟩

theorem sameBool {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a with
  | true => exact (h.mp rfl).symm
  | false =>
    cases b with
    | false => rfl
    | true => exact h.mpr rfl

-- A shared surviving hit locks the whole remaining suffix of the cost
-- order. This holds as soon as the dropped bit was cheapest.
include sep tight in
theorem retained (a : Label r d j) (u : Fin k) (ha : Best s p a (some u)) :
    let b := erase (bits s p a) u
    ValidBits s p (propose s p sep tight b) b := by
  let b := erase (bits s p a) u
  have g : Winner (fun i=>b i=true) (fun i=>(p i).length) k (shortestBit p b) :=
    by unfold shortestBit; exact code_spec ..
  change ValidBits s p (owner s p sep tight (shortestBit p b)) b
  cases e : shortestBit p b with
  | none =>
    rw [e] at g
    have h := (best_iff s p sep tight _ none).mpr rfl
    intro i
    apply sameBool
    exact ⟨fun z=>False.elim (h i i.isLt ((positive ..).mp z)),
      fun z=>False.elim (g i i.isLt z)⟩
  | some v =>
    rw [e] at g
    let c := owner s p sep tight (some v)
    have hc : Best s p c (some v) := (best_iff s p sep tight _ _).mpr rfl
    have hv := (erase_yes s p a u v).mp g.1
    have no : ¬ Accept s c (p u) := by
      intro z
      have t := hc.2 u u.isLt z
      exact hv.1 (Option.some.inj (no_ties s p sep tight a (some v) (some u)
        ⟨hv.2,fun i l h=>Nat.le_trans t (ha.2 i l h)⟩ ha))
    intro i
    apply sameBool
    apply Iff.trans (positive ..)
    apply Iff.trans _ (erase_yes ..).symm
    constructor
    · intro h
      exact ⟨fun eq=>no (eq ▸ h),locked s p c a v i hc.1 hv.2 (hc.2 i i.isLt h) h⟩
    intro h
    exact locked s p a c v i hv.2 hc.1 (g.2 i i.isLt ((erase_yes ..).mpr h)) h.2

-- Conversely, removing any other positive bit leaves the original
-- cheapest hit unchanged. The signature then cannot be genuine.
include sep tight in
theorem erasure_iff (a : Label r d j) (u : Fin k) (pos : Accept s a (p u)) :
    (∃ c, ValidBits s p c (erase (bits s p a) u)) ↔ Best s p a (some u) := by
  refine ⟨?_,fun h=>⟨_,retained s p sep tight a u h⟩⟩
  rintro ⟨c,e⟩
  have f (v : Fin k) : Accept s c (p v) ↔ v≠u ∧ Accept s a (p v) := by
    apply Iff.trans (positive ..).symm
    rw [e]
    exact erase_yes ..
  have g := best_code s p a
  cases l : panelCode s p a with
  | none =>
    rw [l] at g
    exact False.elim (g u u.isLt pos)
  | some i =>
    rw [l] at g
    by_cases h : i=u
    · exact h ▸ g
    have hc : Best s p c (some i) :=
      ⟨(f i).mpr ⟨h,g.1⟩,fun v k t=>g.2 v k ((f v).mp t).2⟩
    have eq := ((best_iff s p sep tight _ _).mp g).symm.trans ((best_iff s p sep tight _ _).mp hc)
    exact False.elim (((f u).mp (eq ▸ pos)).1 rfl)

include sep tight in
theorem detectable (a : Label r d j) (u : Fin k) (h : Accept s a (p u)) :
    inspect s p sep tight (erase (bits s p a) u)=none ↔ panelCode s p a≠some u := by
  apply Iff.trans (rejects ..)
  exact ⟨fun n e=>n ((erasure_iff s p sep tight a u h).mpr (e ▸ best_code s p a)),
    fun n e=>n (no_ties s p sep tight _ _ _ (best_code s p a)
      ((erasure_iff s p sep tight a u h).mp e))⟩

def parent (sep : Separates s p) (tight : count r d 0 j=k+1)
    (a : Label r d j) :=
  match panelCode s p a with
  | none => a
  | some u => propose s p sep tight (erase (bits s p a) u)

include sep tight in
theorem step (a : Label r d j) (u : Fin k) (e : panelCode s p a=some u) :
    bits s p a u=true ∧
    inspect s p sep tight (erase (bits s p a) u)=some (parent s p sep tight a) ∧
    parent s p sep tight a≠a := by
  have g := best_code s p a
  rw [e] at g
  have t := (positive s p a u).mpr g.1
  unfold parent
  rw [e]
  have h := retained s p sep tight a u g
  refine ⟨t,(inspect_iff ..).mpr h,?_⟩
  intro eq
  dsimp only at eq
  have q := h u
  rw [eq,t] at q
  unfold erase at q
  rw [if_pos rfl] at q
  nomatch q

include sep tight in
theorem corruption (nonempty : 0<k) :
    ∃ a c : Label r d j, ∃ u, a≠c ∧ bits s p a u=true ∧
      inspect s p sep tight (erase (bits s p a) u)=some c := by
  let u : Fin k := ⟨0,nonempty⟩
  let a := owner s p sep tight (some u)
  obtain ⟨t,v,w⟩ := step s p sep tight a u (owner_code ..)
  exact ⟨a,_,u,fun e=>w e.symm,t,v⟩

#print axioms erase_yes
#print axioms retained
#print axioms erasure_iff
#print axioms detectable
#print axioms parent
#print axioms step
#print axioms corruption

def total (b : Fin k → Bool) : (m : Nat) → m≤k → Nat
  | 0,_ => 0
  | m+1,h => if b ⟨m,h⟩ then (total b m (Nat.le_of_succ_le h))+1
     else total b m (Nat.le_of_succ_le h)

theorem tally_le (b : Fin k → Bool) (m : Nat) (h : m≤k) : total b m h ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [total]
    split
    · exact Nat.succ_le_succ (ih _)
    exact Nat.le_succ_of_le (ih _)

theorem tally_eq (b c : Fin k → Bool) (m : Nat) (h : m≤k)
    (g : ∀ v, v.val<m → c v=b v) : total c m h=total b m h := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total,total,g ⟨m,h⟩ (Nat.lt_succ_self _),ih _ (fun v l=>g v (Nat.lt_succ_of_lt l))]

theorem remove_one (b c : Fin k → Bool) (u : Fin k) (pos : b u=true)
    (e : ∀ v, c v=erase b u v) (m : Nat) (h : m≤k) (l : u.val<m) :
    total b m h=total c m h+1 := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ m ih =>
    rw [total,total,e]
    unfold erase
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with g|g
    · have z : (⟨m,h⟩ : Fin k)=u := Fin.ext g.symm
      have q := tally_eq b c m (Nat.le_of_succ_le h) (fun v j=>by
        have n : v≠u := fun t=>Nat.ne_of_lt j ((congrArg Fin.val t).trans g)
        rw [e,erase,if_neg n])
      rw [z,pos,if_pos rfl,if_pos rfl,q]
      rfl
    have z : (⟨m,h⟩ : Fin k)≠u := fun t=>Nat.ne_of_lt g (congrArg Fin.val t.symm)
    rw [if_neg z,ih _ g]
    split <;> rfl

def weight (a : Label r d j) := total (bits s p a) k (Nat.le_refl _)

include sep tight in
theorem decreases (a : Label r d j) (u : Fin k) (e : panelCode s p a=some u) :
    weight s p a=weight s p (parent s p sep tight a)+1 := by
  obtain ⟨b,t,_⟩ := step s p sep tight a u e
  exact remove_one _ _ u b ((inspect_iff ..).mp t) k (Nat.le_refl _) u.isLt

include sep tight in
theorem root_iff (a : Label r d j) :
    a=owner s p sep tight none ↔ weight s p a=0 := by
  constructor
  · intro e
    rw [e]
    have z := (inspect_iff ..).mp (zero_row s p sep tight)
    have all (m : Nat) (h : m≤k) : total (bits s p (owner s p sep tight none)) m h=0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [total,z]
        exact ih _
    exact all _ _
  intro h
  cases e : panelCode s p a with
  | none => exact (code_owner s p sep tight a).symm.trans (congrArg (owner s p sep tight) e)
  | some u =>
    rw [decreases s p sep tight a u e] at h
    nomatch h

def climb (sep : Separates s p) (tight : count r d 0 j=k+1) :
    Nat → Label r d j → Label r d j
  | 0,a => a
  | m+1,a => climb sep tight m (parent s p sep tight a)

include sep tight in
theorem rooted (a : Label r d j) (m : Nat) :
    climb s p sep tight m a=owner s p sep tight none ↔ weight s p a≤m := by
  induction m generalizing a with
  | zero =>
    exact (root_iff s p sep tight a).trans ⟨fun e=>Nat.le_of_eq e,fun l=>Nat.le_zero.mp l⟩
  | succ m ih =>
    rw [climb]
    apply Iff.trans (ih _)
    cases e : panelCode s p a with
    | none =>
      have z := (code_owner s p sep tight a).symm.trans (congrArg (owner s p sep tight) e)
      unfold parent
      rw [e]
      have b := (root_iff s p sep tight a).mp z
      dsimp only
      rw [b]
      exact ⟨fun _=>Nat.zero_le _,fun _=>Nat.zero_le _⟩
    | some u =>
      rw [decreases s p sep tight a u e]
      exact ⟨Nat.succ_le_succ,Nat.le_of_succ_le_succ⟩

include sep tight in
theorem reaches_root (a : Label r d j) :
    climb s p sep tight k a=owner s p sep tight none :=
  (rooted s p sep tight a k).mpr (tally_le ..)

include sep tight in
theorem unique_step (a c : Label r d j) (u : Fin k)
    (h : Accept s a (p u)) :
    ValidBits s p c (erase (bits s p a) u) ↔
    panelCode s p a=some u ∧ c=parent s p sep tight a := by
  constructor
  · intro g
    have e := no_ties s p sep tight _ _ _ (best_code s p a)
      ((erasure_iff s p sep tight a u h).mp ⟨c,g⟩)
    exact ⟨e,Option.some.inj (((inspect_iff s p sep tight c _).mpr g).symm.trans
      (step s p sep tight a u e).2.1)⟩
  rintro ⟨e,t⟩
  rw [t]
  exact (inspect_iff ..).mp (step s p sep tight a u e).2.1

#print axioms tally_le
#print axioms tally_eq
#print axioms remove_one
#print axioms decreases
#print axioms root_iff
#print axioms rooted
#print axioms reaches_root
#print axioms unique_step
end FreeProofAction.SuffixPanel
