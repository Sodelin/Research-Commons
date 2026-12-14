import PanelSpec
set_option autoImplicit false

/- A sharp nonadaptive lower bound. The argument needs no horizon:
   cost orders the tests, and a common hit locks all tests of no lower cost.
   For k tests the shortest positive index, plus one miss sentinel,
   determines the whole response vector. -/
namespace FreeProofAction.SuffixPanel
variable {k n : Nat}

def Winner (hit : Fin k → Prop) (cost : Fin k → Nat) (m : Nat) :
    Option (Fin k) → Prop
  | none => ∀ v, v.val < m → ¬ hit v
  | some i => hit i ∧ ∀ v, v.val < m → hit v → cost i ≤ cost v

-- Scan a bounded initial segment. A rejected entry is never a candidate.
def choose (hit : Fin k → Prop) (test : ∀ i, Decidable (hit i))
    (cost : Fin k → Nat) : (m : Nat) → m ≤ k →
    {o : Option (Fin k) // Winner hit cost m o}
  | 0, _ => ⟨none, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | m+1, b => by
    let j : Fin k := ⟨m,b⟩
    have prior (v : Fin k) (h : v.val < m+1) : v.val < m ∨ v = j :=
      (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h)).elim
        (fun e => .inr (Fin.ext e)) Or.inl
    letI : Decidable (hit j) := test j
    match choose hit test cost m (Nat.le_of_succ_le b) with
    | ⟨none, h⟩ =>
      if a : hit j then
        exact ⟨some j, a, fun v hv t => (prior v hv).elim
          (fun l => False.elim (h v l t)) (fun e => e.symm ▸ Nat.le_refl _)⟩
      else
        exact ⟨none, fun v hv t => (prior v hv).elim
          (fun l => h v l t) (fun e => a (e ▸ t))⟩
    | ⟨some i,h⟩ =>
      if a : hit j then
        if c : cost i ≤ cost j then
          exact ⟨some i, h.1, fun v hv t => (prior v hv).elim
            (fun l => h.2 v l t) (fun e => e.symm ▸ c)⟩
        else
          exact ⟨some j, a, fun v hv t => (prior v hv).elim
            (fun l => Nat.le_trans (Nat.le_of_not_ge c) (h.2 v l t))
            (fun e => e.symm ▸ Nat.le_refl _)⟩
      else
        exact ⟨some i, h.1, fun v hv t => (prior v hv).elim
          (fun l => h.2 v l t) (fun e => False.elim (a (e ▸ t)))⟩

def code (hit : Fin k → Prop) (test : ∀ i, Decidable (hit i))
    (cost : Fin k → Nat) := (choose hit test cost k (Nat.le_refl _)).val

theorem code_spec (hit : Fin k → Prop) (test : ∀ i, Decidable (hit i))
    (cost : Fin k → Nat) : Winner hit cost k (code hit test cost) :=
  (choose hit test cost k (Nat.le_refl _)).property

def Locked (hit : Fin n → Fin k → Prop) (cost : Fin k → Nat) :=
  ∀ a b i v, hit a i → hit b i → cost i ≤ cost v → hit a v → hit b v

theorem recover (hit : Fin n → Fin k → Prop) (cost : Fin k → Nat)
    (lock : Locked hit cost) (a b : Fin n) (o : Option (Fin k))
    (ha : Winner (hit a) cost k o) (hb : Winner (hit b) cost k o) :
    ∀ v, hit a v → hit b v := by
  intro v t
  cases o with
  | none => exact False.elim (ha v v.isLt t)
  | some i => exact lock a b i v ha.1 hb.1 (ha.2 v v.isLt t) t

theorem code_injective (hit : Fin n → Fin k → Prop)
    (test : ∀ a i, Decidable (hit a i)) (cost : Fin k → Nat)
    (lock : Locked hit cost) (sep : ∀ a b, (∀ v, hit a v ↔ hit b v) → a=b)
    (a b : Fin n)
    (e : code (hit a) (test a) cost = code (hit b) (test b) cost) : a=b := by
  have ha := code_spec (hit a) (test a) cost
  have hb := code_spec (hit b) (test b) cost
  rw [e] at ha
  exact sep a b (fun v => ⟨recover hit cost lock a b _ ha hb v,
    recover hit cost lock b a _ hb ha v⟩)

def number : Option (Fin k) → Nat
  | none => k
  | some i => i.val

theorem number_bound (o : Option (Fin k)) : number o < k+1 := by
  cases o with
  | none => exact Nat.lt_succ_self _
  | some i => exact Nat.lt_succ_of_lt i.isLt

theorem number_unique (a b : Option (Fin k)) (eq : number a = number b) : a=b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact False.elim (Nat.ne_of_lt j.isLt eq.symm)
  | some i =>
    cases b with
    | none => exact False.elim (Nat.ne_of_lt i.isLt eq)
    | some j => exact congrArg some (Fin.ext eq)

-- The initial-segment adapter follows SuffixMachine.finite.
theorem capacity (encode : Fin n → Option (Fin k))
    (inj : ∀ a b, encode a = encode b → a=b) : n ≤ k+1 := by
  rcases Nat.lt_or_ge (k+1) n with l|l
  · let liftIndex : Nat → Fin n := fun i =>
      if h : i ≤ k+1 then ⟨i,Nat.le_trans (Nat.succ_le_succ h) l⟩ else ⟨k+1,l⟩
    have idx (i : Nat) (hi : i ≤ k+1) : (liftIndex i).val = i := by
      unfold liftIndex;rw [dif_pos hi]
    obtain ⟨i,j,g,t,u⟩ := PrimeOrbit.pigeon (k+1) (fun i => number (encode (liftIndex i)))
      (fun _ _ => number_bound _)
    have q := congrArg Fin.val (inj (liftIndex i) (liftIndex j) (number_unique _ _ u))
    rw [idx i (Nat.le_trans (Nat.le_of_lt g) t),idx j t] at q
    exact False.elim (Nat.ne_of_lt g q)
  exact l

theorem bound (hit : Fin n → Fin k → Prop)
    (test : ∀ a i, Decidable (hit a i)) (cost : Fin k → Nat)
    (lock : Locked hit cost) (sep : ∀ a b, (∀ v, hit a v ↔ hit b v) → a=b) :
    n ≤ k+1 :=
  capacity (fun a => code (hit a) (test a) cost) (code_injective hit test cost lock sep)

open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open SuffixWitness (Accept)
open RadixPhase (Letter)
open SuffixCount (count computed)
open VisibleSuffix (forward reflect_hit)
variable {r d : Body} {j : Nat}

theorem locked (s : Ready r d j) (p : Fin k → List (Letter r)) :
    Locked (fun a v => Accept s a (p v)) (fun v => (p v).length) := by
  intro a b i v u w le t
  have e := reflect_hit (computed ..) (p i) rfl
    ((reads s a _).mp u) ((reads s b _).mp w)
  exact (reads s b _).mpr ((forward (computed ..) e (p v) le).mp ((reads s a _).mp t))

def testLabel (s : Ready r d j) (a : Label r d j) (w : List (Letter r)) :
    Decidable (Accept s a w) := by unfold Accept; infer_instance

theorem lower (s : Ready r d j) (p : Fin k → List (Letter r))
    (h : Separates s p) : count r d 0 j ≤ k+1 :=
  bound (fun a v => Accept s a (p v)) (fun a v => testLabel s a (p v))
    (fun v => (p v).length) (locked s p) h

#print axioms Winner
#print axioms choose
#print axioms code
#print axioms code_spec
#print axioms Locked
#print axioms recover
#print axioms code_injective
#print axioms number
#print axioms number_bound
#print axioms number_unique
#print axioms capacity
#print axioms bound
#print axioms locked
#print axioms testLabel
#print axioms lower
end FreeProofAction.SuffixPanel
