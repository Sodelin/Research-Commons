import Lean
namespace AdaptiveNamedLength

-- All deterministic adaptive choices are encoded in the two continuation branches.
inductive Plan
  | stop : Bool → Plan
  | probe : Nat → Plan → Plan → Plan

def run (oracle : Nat→Bool) : Plan→Bool
  | .stop b => b
  | .probe i onShort onLong => if oracle i then run oracle onLong else run oracle onShort

def trace (oracle : Nat→Bool) : Plan→List Nat
  | .stop _ => []
  | .probe i onShort onLong =>
      i::(if oracle i then trace oracle onLong else trace oracle onShort)

def allShort (_ : Nat) : Bool := false
def flipped (j i : Nat) : Bool := decide (i=j)
def zeroTrace (p : Plan) : List Nat := trace allShort p

def depthBudget : Plan→Nat
  | .stop _ => 0
  | .probe _ p q => 1+max (depthBudget p) (depthBudget q)

theorem trace_within_budget (oracle : Nat→Bool) (p : Plan) :
    (trace oracle p).length≤depthBudget p := by
  induction p with
  | stop b => simp [trace,depthBudget]
  | probe i l r hl hr =>
    simp only [trace,depthBudget,List.length_cons]
    split
    · have hh := Nat.le_trans hr (Nat.le_max_right (depthBudget l) (depthBudget r))
      omega
    · have hh := Nat.le_trans hl (Nat.le_max_left (depthBudget l) (depthBudget r))
      omega

theorem same_zero_path (oracle : Nat→Bool) (p : Plan)
    (h : ∀ i∈zeroTrace p, oracle i=false) :
    run oracle p=run allShort p ∧ trace oracle p=zeroTrace p := by
  induction p with
  | stop b => exact ⟨rfl,rfl⟩
  | probe i l r hl hr =>
    have hi := h i (show i∈zeroTrace (.probe i l r) from List.mem_cons.mpr (Or.inl rfl))
    have hk : ∀ k∈zeroTrace l, oracle k=false := fun k hk =>
      h k (show k∈zeroTrace (.probe i l r) from List.mem_cons.mpr (Or.inr hk))
    have ht := hl hk
    exact ⟨by simp [run,allShort,hi,ht.1],by
      change trace oracle (.probe i l r)=trace allShort (.probe i l r)
      simp [trace,allShort,hi,ht.2,zeroTrace]⟩

theorem hide_one_leaf (p : Plan) (j : Nat) (hj : j∉zeroTrace p) :
    run (flipped j) p=run allShort p ∧ trace (flipped j) p=zeroTrace p :=
  same_zero_path (flipped j) p (by
    intro i hi
    unfold flipped
    have hd : i≠j := fun he => hj (he ▸ hi)
    simp [hd])

def Checks (leaves : Nat) (p : Plan) : Prop :=
  ∀ oracle, run oracle p=true ↔ ∀ i, i<leaves→oracle i=false

theorem checker_probes_all (leaves : Nat) (p : Plan) (hp : Checks leaves p) :
    ∀ i, i<leaves→i∈zeroTrace p := by
  intro i hi
  by_cases h : i∈zeroTrace p
  · exact h
  · have hr : run allShort p=true := (hp allShort).mpr (fun _ _ => rfl)
    have hf := (hide_one_leaf p i h).1
    rw [hr] at hf
    have hk := (hp (flipped i)).mp hf i hi
    simp [flipped] at hk

def eraseOne (i : Nat) : List Nat → List Nat
  | [] => []
  | k::ks => if i=k then ks else k::eraseOne i ks

theorem erase_one_length (i : Nat) (xs : List Nat) (h : i∈xs) :
    (eraseOne i xs).length+1=xs.length := by
  induction xs with
  | nil => simp at h
  | cons k ks ih =>
    by_cases he : i=k
    · rw [eraseOne,if_pos he]
      rfl
    · have ht : i∈ks := (List.mem_cons.mp h).resolve_left he
      rw [eraseOne,if_neg he]
      simp only [List.length_cons]
      rw [ih ht]

theorem erase_keeps_other (i j : Nat) (xs : List Nat) (hne : j≠i) (h : j∈xs) :
    j∈eraseOne i xs := by
  induction xs with
  | nil => simp at h
  | cons k ks ih =>
    by_cases he : i=k
    · rw [eraseOne,if_pos he]
      have hnk : j≠k := fun hj => hne (hj.trans he.symm)
      exact (List.mem_cons.mp h).resolve_left hnk
    · rw [eraseOne,if_neg he]
      exact List.mem_cons.mpr ((List.mem_cons.mp h).imp id ih)

theorem cover_len (n : Nat) (xs : List Nat) (h : ∀ i,i<n→i∈xs) : n≤xs.length := by
  induction n generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hmem := h n (Nat.lt_succ_self n)
    have ht := erase_one_length n xs hmem
    have hh : ∀ i,i<n→i∈eraseOne n xs := by
      intro i hi
      exact erase_keeps_other n i xs (Nat.ne_of_lt hi)
        (h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hc := ih (eraseOne n xs) hh
    rw [←ht]
    exact Nat.succ_le_succ hc

theorem binary_probe_lower_bound (d : Nat) (p : Plan) (h : Checks (2^d) p) :
    2^d≤(zeroTrace p).length ∧ 2^d≤depthBudget p := by
  have hc := cover_len (2^d) (zeroTrace p) (checker_probes_all (2^d) p h)
  exact ⟨hc,Nat.le_trans hc (trace_within_budget allShort p)⟩

-- A finite path length oracle for the binary payload.
def lengthAt (d : Nat) (oracle : Nat→Bool) (i : Nat) : Nat :=
  d + if oracle i then 1 else 0

theorem length_encodes_bit (d i : Nat) (oracle : Nat→Bool) :
    lengthAt d oracle i=d ↔ oracle i=false := by
  unfold lengthAt
  cases h : oracle i with
  | false =>
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  | true =>
    constructor
    · intro he
      exact False.elim ((Nat.ne_of_gt (Nat.lt_succ_self d)) he)
    · intro he
      contradiction

def enumerate (start : Nat) : Nat→Plan
  | 0 => .stop true
  | k+1 => .probe start (enumerate (start+1) k) (.stop false)

theorem enum_correct (start count : Nat) (o : Nat→Bool) :
    run o (enumerate start count)=true ↔ ∀ i,start≤i→i<start+count→o i=false := by
  induction count generalizing start with
  | zero =>
    constructor
    · intro h i hi hj
      omega
    · intro h
      rfl
  | succ k ih =>
    change (if o start then false else run o (enumerate (start+1) k))=true ↔ _
    cases h : o start with
    | false =>
      rw [if_neg (by simp [h]),ih]
      constructor
      · intro hh i h1 h2
        by_cases he : i=start
        · simpa [he] using h
        · exact hh i (by omega) (by omega)
      · intro hh i h1 h2
        exact hh i (by omega) (by omega)
    | true =>
      rw [if_pos (by simp [h])]
      constructor
      · intro hc
        contradiction
      · intro hh
        have hk := hh start (Nat.le_refl start) (by omega)
        simp [h] at hk

theorem enum_budget (start count : Nat) : depthBudget (enumerate start count)=count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp [depthBudget,enumerate,ih,Nat.add_comm]

theorem binary_probe_bound_attained (d : Nat) :
    ∃ p, Checks (2^d) p ∧ depthBudget p=2^d := by
  refine ⟨enumerate 0 (2^d),?_,enum_budget _ _⟩
  intro o
  simpa using enum_correct 0 (2^d) o

#print axioms same_zero_path
#print axioms hide_one_leaf
#print axioms binary_probe_lower_bound
#print axioms length_encodes_bit
#print axioms binary_probe_bound_attained
end AdaptiveNamedLength
