import Lean
namespace LiveDagObserver

inductive Node (α : Type)
  | atom : α → Node α
  | pair : Nat → Nat → Node α
deriving Repr

def relabel {α : Type} (f : Nat→Nat) : Node α → Node α
  | .atom a => .atom a
  | .pair l r => .pair (f l) (f r)

abbrev Graph (α : Type) := Nat→Option (Node α)

def readFuel {α : Type} (combine : α→α→α) (g : Graph α) :
    Nat→Nat→Option α
  | 0,_ => none
  | n+1,i => do
    let op ← g i
    match op with
    | .atom a => pure a
    | .pair l r =>
      let v ← readFuel combine g n l
      let w ← readFuel combine g n r
      pure (combine v w)

def DependencyClosed {α : Type} (g : Graph α) (live : Nat→Prop) : Prop :=
  ∀ i l r, live i → g i=some (.pair l r) → live l ∧ live r

def Compatible {α : Type} (g h : Graph α) (live : Nat→Prop) (f : Nat→Nat) : Prop :=
  ∀ i, live i → h (f i)=(g i).map (relabel f)

theorem rekey_replay {α : Type} (combine : α→α→α) (g h : Graph α)
    (live : Nat→Prop) (f : Nat→Nat) (hc : DependencyClosed g live)
    (ha : Compatible g h live f) (n i : Nat) (hi : live i) :
    readFuel combine h n (f i)=readFuel combine g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hk := ha i hi
    cases hg : g i with
    | none => simp [readFuel,hk,hg]
    | some z =>
      cases z with
      | atom a => simp [readFuel,hk,hg,relabel]
      | pair l r =>
        have hs := hc i l r hi hg
        simp [readFuel,hk,hg,relabel,ih l hs.1,ih r hs.2]

def eraseDead {α : Type} (g : Graph α) (live : Nat→Bool) : Graph α :=
  fun i => if live i then g i else none

theorem relabel_id {α : Type} (r : Node α) : relabel id r=r := by
  cases r <;> rfl

theorem stable_id_pruning {α : Type} (combine : α→α→α) (g : Graph α)
    (live : Nat→Bool) (h : DependencyClosed g (fun i=>live i=true))
    (n i : Nat) (hi : live i=true) :
    readFuel combine (eraseDead g live) n i=readFuel combine g n i := by
  apply rekey_replay combine g (eraseDead g live) (fun i=>live i=true) id h
  · intro k hk
    cases hg : g k <;> simp [eraseDead,hk,hg,relabel_id]
  · exact hi

theorem observer_stable_pruning {α β : Type} (ob : α→β) (combine : α→α→α)
    (g : Graph α) (live : Nat→Bool) (h : DependencyClosed g (fun i=>live i=true))
    (n i : Nat) (hi : live i=true) :
    (readFuel combine (eraseDead g live) n i).map ob=(readFuel combine g n i).map ob := by
  rw [stable_id_pruning combine g live h n i hi]

-- The least syntactic root dependency cone. A concrete pruner may use a
-- decidable bitmap agreeing on these IDs; no global computability premise.
inductive Needed {α : Type} (g : Graph α) (root : Nat) : Nat→Prop
  | root_mem : Needed g root root
  | left {i l r : Nat} : Needed g root i → g i=some (.pair l r) → Needed g root l
  | right {i l r : Nat} : Needed g root i → g i=some (.pair l r) → Needed g root r

theorem needed_closed {α : Type} (g : Graph α) (root : Nat) :
    DependencyClosed g (Needed g root) := by
  intro i l r hi h
  exact ⟨Needed.left hi h,Needed.right hi h⟩

theorem prune_and_rekey_root {α β : Type} (ob : α→β) (combine : α→α→α)
    (g h : Graph α) (f : Nat→Nat) (root fuel : Nat)
    (preserve : Compatible g h (Needed g root) f) :
    (readFuel combine h fuel (f root)).map ob=(readFuel combine g fuel root).map ob := by
  rw [rekey_replay combine g h (Needed g root) f (needed_closed g root)
    preserve fuel root Needed.root_mem]

-- Serialized rows are newest first. References are still oldest-first IDs.
def oldestIndex {α : Type} (rows : List (Node α)) : Graph α :=
  fun i=>rows.reverse[i]?

def before (i : Nat) : Node Nat → Bool
  | .atom _ => true
  | .pair l r => decide (l<i ∧ r<i)

def legal (rows : List (Node Nat)) : Bool :=
  (List.range rows.length).all fun i =>
    match oldestIndex rows i with
    | none => false
    | some op => before i op

def countActions (rows : List (Node Nat)) (fuel root : Nat) : Option Nat :=
  readFuel Nat.add (oldestIndex rows) fuel root

def initial : List (Node Nat) := [.pair 0 0,.atom 1]
def staleInsertion : List (Node Nat) := [.pair 0 0,.atom 1,.atom 7]
def fixedInsertion : List (Node Nat) := [.pair 1 1,.atom 1,.atom 7]
def unpruned : List (Node Nat) := [.pair 1 1,.atom 1,.atom 7]
def naivePrune : List (Node Nat) := [.pair 1 1,.atom 1]

example : legal initial=true ∧ countActions initial 2 1=some 2 := by decide
example : legal staleInsertion=true ∧ countActions staleInsertion 3 2=some 14 := by decide
example : legal fixedInsertion=true ∧ countActions fixedInsertion 3 2=some 2 := by decide
example : legal naivePrune=false ∧ countActions naivePrune 3 1=none := by decide
example : legal [.atom 0,.pair 1 1]=false := by decide

def doublingTape : Nat→List (Node Nat)
  | 0 => [.atom 1]
  | n+1 => .pair n n :: doublingTape n

theorem doubling_rows (n : Nat) : (doublingTape n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [doublingTape,ih]

def infiniteDouble : Graph Nat
  | 0 => some (.atom 1)
  | n+1 => some (.pair n n)

theorem count_doubling (n : Nat) :
    readFuel Nat.add infiniteDouble (n+1) n=some (2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (do
      let v ← readFuel Nat.add infiniteDouble (n+1) n
      let w ← readFuel Nat.add infiniteDouble (n+1) n
      pure (v+w))=some (2^(n+1))
    rw [ih]
    simp [Nat.pow_succ,Nat.mul_two]

example : (doublingTape 7).length=8 ∧ legal (doublingTape 7)=true ∧
    countActions (doublingTape 7) 8 7=some 128 := by decide

#eval (countActions initial 2 1,countActions staleInsertion 3 2,
  countActions fixedInsertion 3 2,countActions (doublingTape 7) 8 7)
#print axioms rekey_replay
#print axioms stable_id_pruning
#print axioms observer_stable_pruning
#print axioms needed_closed
#print axioms prune_and_rekey_root
#print axioms count_doubling
end LiveDagObserver
