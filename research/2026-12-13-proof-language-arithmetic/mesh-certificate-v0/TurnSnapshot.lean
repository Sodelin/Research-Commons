import TurnLocalPass
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {n i j t h d m : Nat} {F : Nat → Vertex} {k : Int}
variable {A S : Type}
variable {G : Nat → Vertex} {r u a b l : Nat} {ts : Forest h d}

theorem audit_eq (e : EqualOn n F G) (c : ∀ i, i≤n → UnitVertex (F i))
    (p : ∀ i, i≤n → UnitVertex (G i)) (k : Int) :
    solveFast c k=solveFast p k := by
  rw [precise,precise,solve_eq e c p]

-- Querying the cached solver does not invoke the source. The finite
-- agreement proof is used only to discharge the erased unit input proof.
def source (b : Bank Vertex h) (j : Nat) := (fetch b j).1

structure Snapshot (n : Nat) (F : Nat → Vertex) where
  bank : Bank Vertex (plan n).1
  agree : EqualOn n F (source bank)

def Snapshot.run (s : Snapshot n F) (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) : Audit :=
  solveFast (n:=n) (F:=source s.bank) (fun i u => (s.agree i u) ▸ c i u) k

theorem run_eq (s : Snapshot n F) (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) :
    s.run c k=solveFast c k :=
  (audit_eq s.agree c _ k).symm

-- No unit check or oracle bounds are required merely to construct the cache.
-- The right-hand continuation indices are ghost variables in the proof.
def copy (n : Nat) (s : S) (step : Nat → S → Vertex × S) :=
  fill (n+1) RealTurn.one step (plan n).1 0 s

theorem capacity (n : Nat) : n+1≤2^(plan n).1 := by
  rw [planned]
  exact Nat.le_of_lt (scale_bound n).1

theorem copied (n : Nat) (s : Nat → S) (step : Nat → S → Vertex × S)
    (law : ∀ i, i≤n → step i (s i)=(F i,s (i+1))) :
    let a := copy n (s 0) step
    a.calls=n+1 ∧ a.forks=width (depth n) ∧ a.state=s (n+1) ∧
    EqualOn n F (source a.bank) ∧
    ∀ j, (fetch a.bank j).2=depth n := by
  obtain ⟨u,v,w,z⟩ := complete F s RealTurn.one step
    (fun i e => law i (Nat.le_of_lt_succ e)) (capacity n)
  refine ⟨u,v.trans (congrArg width (congrArg Prod.fst (planned n))),w,?_,?_⟩
  · intro i b
    exact (congrArg Prod.fst (z i (Nat.succ_le_succ b))).symm
  intro j
  exact (steps _ j).trans (congrArg Prod.fst (planned n))

structure Loaded (S : Type) (n : Nat) (F : Nat → Vertex) where
  snapshot : Snapshot n F
  rest : S
  calls : Nat
  forks : Nat

def receive (n : Nat) (s : Nat → S) (step : Nat → S → Vertex × S)
    (law : ∀ i, i≤n → step i (s i)=(F i,s (i+1))) : Loaded S n F :=
  let a := copy n (s 0) step
  ⟨⟨a.bank,(copied n s step law).2.2.2.1⟩,a.state,a.calls,a.forks⟩

theorem received (n : Nat) (s : Nat → S) (step : Nat → S → Vertex × S)
    (law : ∀ i, i≤n → step i (s i)=(F i,s (i+1))) :
    let a := receive n s step law
    a.calls=n+1 ∧ a.forks=width (depth n) ∧ a.rest=s (n+1) ∧
    ∀ c k, a.snapshot.run c k=solveFast c k := by
  obtain ⟨u,v,w,_⟩ := copied n s step law
  exact ⟨u,v,w,fun c k => run_eq _ c k⟩

def stage (n : Nat) (F : Nat → Vertex) : Loaded Unit n F :=
  receive n (fun _ => ()) (fun i _ => (F i,())) (fun _ _ => rfl)

theorem once (n : Nat) (F : Nat → Vertex) :
    let a := stage n F
    a.calls=n+1 ∧ a.forks=width (depth n) ∧
    ∀ c k, a.snapshot.run c k=solveFast c k := by
  obtain ⟨u,v,_,w⟩ := received (F:=F) n (fun _ => ()) (fun i _ => (F i,())) (fun _ _ => rfl)
  exact ⟨u,v,w⟩

#print axioms audit_eq
#print axioms run_eq
#print axioms capacity
#print axioms copied
#print axioms received
#print axioms once
end TurnFlux.Pivot.Batch.Address
