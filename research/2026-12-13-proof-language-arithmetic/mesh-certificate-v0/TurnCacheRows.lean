import TurnAddress
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {n i j t h d m : Nat} {F : Nat → Vertex} {k : Int}
variable {A S : Type}

-- One nonrecursive four-register file stores the most recent positions.
structure Registers where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def bump (r : Registers) (q i : Nat) : Registers :=
  ⟨if q=0 then i else r.a,if q=1 then i else r.b,
   if q=2 then i else r.c,if q=3 then i else r.d⟩

def pick (r : Registers) : Nat → Nat
  | 0 => r.a
  | 1 => r.b
  | 2 => r.c
  | _ => r.d

def regs (a : Classes) : Registers := ⟨a.last 0,a.last 1,a.last 2,a.last 3⟩

def mark (F : Nat → Vertex) (i : Nat) (r : Registers) :=
  let q := quadrant (F i)
  (q,bump r q i)

def tags (n : Nat) (F : Nat → Vertex) :=
  fill (n+1) 0 (mark F) (depth n) 0 ⟨0,0,0,0⟩

theorem tags_ok (n : Nat) (F : Nat → Vertex) :
    let a := tags n F
    a.calls=n+1 ∧ a.forks=width (depth n) ∧
    (∀ t, t<4 → pick a.state t=(classify F (n+1)).last t) ∧
    ∀ i, i≤n → fetch a.bank i=((classify F (n+1)).tag i,depth n) := by
  obtain ⟨w,x,y,z⟩ := complete (fun i => quadrant (F i)) (fun i => regs (classify F i)) 0
    (mark F) (fun _ _ => rfl) (Nat.le_of_lt (scale_bound n).1)
  refine ⟨w,x,?_,?_⟩
  · intro t p
    change pick (fill (n+1) 0 (mark F) (depth n) 0 (regs (classify F 0))).state t=_
    rw [y]
    rcases up_to_3 (Nat.le_of_lt_succ p) with rfl|rfl|rfl|rfl <;> rfl
  intro i p
  rw [lookup (Nat.succ_le_succ p)]
  exact z i (Nat.succ_le_succ p)

def view (a : Fill Nat Registers h) : Classes :=
  ⟨fun i => (fetch a.bank i).1,pick a.state,2*a.calls⟩

theorem src_ok (n : Nat) (F : Nat → Vertex) (u : t<4) (i : Nat) :
    src n (view (tags n F)) t i=src n (classify F (n+1)) t i := by
  obtain ⟨_,_,r,g⟩ := tags_ok n F
  unfold src view
  dsimp only
  rw [r t u]
  by_cases e : i≤n
  · rw [if_pos e,if_pos e,g i e]
  rw [if_neg e,if_neg e]

theorem build_ok (c : ∀ i, i≤n → UnitVertex (F i)) (h : Nat) (u : d≤4) :
    build c (view (tags n F)) h d=build c (classify F (n+1)) h d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [build,build,ih (Nat.le_of_succ_le u),congr_sort _ _ _ (src_ok n F u)]

-- The predecessor output index is stored together with running totals.
structure Stats where
  ok : Bool
  hits : Nat
  signs : Nat

def stats (t : Table) : Stats := ⟨t.ok,t.hits,t.signs⟩
def record (k : Int) (F : Nat → Vertex) (ts : Forest h d) (i : Nat) (s : Stats) :
    Option Nat × Stats :=
  let y := probe k F (F i) ts
  (y.index,⟨s.ok && y.index.isSome,s.hits+y.hits,s.signs+y.signs⟩)

def rowsAt (n : Nat) (k : Int) (F : Nat → Vertex) (ts : Forest h d) :=
  fill (n+1) none (record k F ts) (depth n) 0 ⟨true,0,0⟩

theorem rows_ok (n : Nat) (k : Int) (F : Nat → Vertex) (ts : Forest h d) :
    let a := rowsAt n k F ts
    let t := tab k F ts (n+1)
    a.calls=n+1 ∧ a.forks=width (depth n) ∧ a.state=stats t ∧
    ∀ i, i≤n → fetch a.bank i=(t.atRow i,depth n) := by
  obtain ⟨w,x,y,z⟩ := complete (fun i => (probe k F (F i) ts).index)
    (fun i => stats (tab k F ts i)) none (record k F ts)
    (fun _ _ => rfl) (Nat.le_of_lt (scale_bound n).1)
  refine ⟨w,x,y,?_⟩
  intro i p
  rw [at_row (Nat.succ_le_succ p)]
  exact z i (Nat.succ_le_succ p)

#print axioms tags_ok
#print axioms src_ok
#print axioms build_ok
#print axioms rows_ok
end TurnFlux.Pivot.Batch.Address
