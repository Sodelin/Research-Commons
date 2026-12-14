import TurnBatch
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch
open CircleChart (Vertex UnitVertex)

variable {n i j t h d : Nat} {F : Nat → Vertex} {k : Int}

def pop : Sort.Run → Sort.Run
  | [] => []
  | _::xs => xs

theorem next_entry (l : Sort.Run) (t : Nat) : Sort.entry (pop l) t=Sort.entry l (t+1) := by
  cases l <;> rfl

def walk : (h : Nat) → Sort.Run → Tree h × Sort.Run × Nat
  | 0,l => (.leaf,l,0)
  | h+1,l =>
    let left := walk h l
    let mid := left.2.1
    let right := walk h (pop mid)
    (.node left.1 (Sort.entry mid 0) right.1,right.2.1,left.2.2+1+right.2.2)

private theorem cancel {a b c : Nat} (u : a+b≤a+c) : b≤c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at u; exact u
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at u
    exact ih (Nat.le_of_succ_le_succ u)

theorem consumes (h : Nat) (l : Sort.Run) :
    (walk h l).2.2=width h ∧
    (width h≤Sort.len l → width h+Sort.len (walk h l).2.1=Sort.len l) := by
  induction h generalizing l with
  | zero => exact ⟨rfl,fun _ => Nat.zero_add _⟩
  | succ h ih =>
    rw [walk,width]
    dsimp only
    obtain ⟨a,b⟩ := ih l
    obtain ⟨p,q⟩ := ih (pop (walk h l).2.1)
    refine ⟨by rw [a,p],?_⟩
    intro v
    have z := b (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) v))
    rw [←z,Nat.add_assoc] at v
    have m := cancel v
    have r : 1+Sort.len (pop (walk h l).2.1)=Sort.len (walk h l).2.1 := by
      cases e : (walk h l).2.1 with
      | nil => rw [e] at m;exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) m))
      | cons x xs => exact Nat.add_comm _ _
    have o := cancel (Nat.le_trans m (Nat.le_of_eq r.symm))
    rw [Nat.add_assoc,q o,Nat.add_assoc,r,z]

theorem walk_eq (h : Nat) (l : Sort.Run) (src : Nat → Nat) (a : Nat)
    (e : ∀ i,Sort.entry l i=src (a+i)) :
    (walk h l).1=pack src h a ∧ ∀ i, Sort.entry (walk h l).2.1 i=src (a+width h+i) := by
  induction h generalizing l a with
  | zero => exact ⟨rfl,e⟩
  | succ h ih =>
    obtain ⟨p,q⟩ := ih l a e
    have f (i : Nat) : Sort.entry (pop (walk h l).2.1) i=src (a+width h+1+i) := by
      rw [next_entry,q,Nat.add_assoc (a+width h) 1 i,Nat.add_comm 1 i]
    obtain ⟨r,s⟩ := ih _ _ f
    rw [walk,pack]
    dsimp only
    refine ⟨by rw [p,q,r,Nat.add_zero (a+width h)],?_⟩
    intro i
    rw [s,width,←Nat.add_assoc a,←Nat.add_assoc a]

def load (a : Cached) (h : Nat) : (d : Nat) → Forest h d × Nat
  | 0 => (.nil,0)
  | d+1 =>
    let q := walk h (a.runs d)
    let b := load a h d
    (.cons q.1 b.1,b.2+q.2.2)

theorem load_eq (a : Cached) (h d : Nat) :
    (load a h d).1=forest h (rows a) d ∧ (load a h d).2=width h*d := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [load,forest]
    dsimp only
    have z := walk_eq h (a.runs d) (rows a d) 0 (fun i => by rw [Nat.zero_add];rfl)
    rw [z.1,ih.1,ih.2,(consumes _ _).1,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

#print axioms next_entry
#print axioms consumes
#print axioms walk_eq
#print axioms load_eq

theorem empty (c : ∀ i, i≤n → UnitVertex (F i)) (h : Nat) (p : t<4) :
    (walk h ((build c (classify F (n+1)) h 4).runs t)).2.1=[] := by
  rw [equiv,stored c h p]
  have e : Sort.len (block c h t).data=width h := (specs c h t).count
  have v := (consumes h (block c h t).data).2 (Nat.le_of_eq e.symm)
  rw [e] at v
  have z := cancel (c:=0) (Nat.le_of_eq v)
  cases u : (walk h (block c h t).data).2.1 with
  | nil => rfl
  | cons x xs =>
    rw [u] at z
    exact False.elim (Nat.not_succ_le_zero _ z)

def forward (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) : Report × Nat :=
  let a := classify F (n+1)
  let h := depth n
  let b := build c a h 4
  let ts := load b h 4
  let cache := tab k F ts.1 (n+1)
  let e := finish n k F cache
  (⟨e.1,a.probes,b.tests,cache.hits+e.2.1,cache.signs,e.2.2⟩,ts.2)

theorem forward_eq (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) :
    forward c k=(solve c k,width (depth n)*4) := by
  unfold forward
  dsimp only
  rw [(load_eq _ _ _).1,(load_eq _ _ _).2]
  rfl

#print axioms empty
#print axioms forward_eq
private theorem demo : ∀ i, i≤3 → UnitVertex (axes i) := by
  intro i u
  rcases up_to_3 u with rfl|rfl|rfl|rfl <;> rfl
#eval forward demo 1
#eval forward (n:=2) (F:=axes) (fun i h => demo i (Nat.le_succ_of_le h)) 1
end TurnFlux.Pivot.Batch
