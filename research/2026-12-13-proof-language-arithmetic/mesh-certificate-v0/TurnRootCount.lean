import TurnBackend
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address.Online
open CircleChart (Vertex UnitVertex)
variable {S : Type} {f : Poll S} {s t : S} {xs : Tape} {F : Nat → Vertex} {h n : Nat}

-- The branch is a natural subtraction, not a new walk of either tree.
private theorem erase_left (m n : Nat) : (m+n)-m=n := by
  induction m with
  | zero => rw [Nat.zero_add,Nat.sub_zero]
  | succ m ih => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub,ih]

theorem residual {a : Build} {j : Nat} (p : Invariant F a j) :
    a.count-a.forks=slots a.stack := by
  rw [←p.joins,erase_left]

-- Do not implement this as an update of build: the old roots field would
-- then still be evaluated. The old cache enters only in erased proofs.
def directBank (f : Poll S) (v : Live f) : Cache S :=
  let z := scan f v start
  let a := z.1
  ⟨z.2,a.count,a.polls,a.forks,a.count-a.forks,packBank a,a.ok,(build f v).valid⟩

theorem same_cache (v : Live f) : directBank f v=build f v := by
  have p := (fed v (trace v).1).2.2
  unfold directBank build
  dsimp only
  rw [residual p]

theorem same_backend (v : Live f) (k : Int) :
    (directBank f v).ask k=(compile v).map (fun b => b.query k) := by
  rw [same_cache,backend]

-- Structural work model: count one inspected Forest constructor, including
-- the terminal one. Do not bill Nat operations, Bank operations or queries
-- here. These are cost recurrences only, not part of the executable path.
def pushWork : {h : Nat} → Forest h → Nat
  | _,.empty => 1
  | _,.gap _ => 1
  | _,.full _ _ t => pushWork t+1

def slotsWork : {h : Nat} → Forest h → Nat
  | _,.empty => 1
  | _,.gap t => slotsWork t+1
  | _,.full _ _ t => slotsWork t+1

def finishWork : {h : Nat} → Forest h → Nat
  | _,.empty => 1
  | _,.gap t => finishWork t+1
  | _,.full _ _ t => finishWork t+1

theorem push_inspections (q : Forest h) (i : Nat) (b : Bank Vertex h) :
    pushWork q = (push q i b).2+1 := by
  induction q generalizing i with
  | empty => rfl
  | gap => rfl
  | full a l t ih =>
    exact congrArg Nat.succ (ih a (.fork i l b))

theorem fringe_inspections (q : Forest h) :
    slotsWork q=levels q+1 ∧ finishWork q=levels q+1 := by
  induction q with
  | empty => exact ⟨rfl,rfl⟩
  | gap t ih | full _ _ t ih =>
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

-- The scan tail takes exactly the same state updates as scan. The end
-- poll itself inspects no Forest, so its charge here is zero.
def scanWork (f : Poll S) (v : Live f) (a : Build) (w : Nat) : Nat :=
  match e : f v.val with
  | none => w
  | some (x,t) => scanWork f ⟨t,Acc.inv v.property ⟨x,e⟩⟩
      (accept a x) (w+pushWork a.stack)
termination_by v
decreasing_by exact ⟨x,e⟩

theorem scan_inspections (e : Ended f s xs t) (d : Stops f s) (a : Build) :
    let z := (scan f ⟨s,d⟩ a).1
    scanWork f ⟨s,d⟩ a (a.forks+a.count)=z.forks+z.count := by
  induction e generalizing a with
  | stop e =>
    rw [scanWork,scan]
    dsimp only
    split
    · split
      · rfl
      next w => rw [e] at w;cases w
    next z =>
      rw [e] at z
      cases z
  | @more s t u x xs e _ ih =>
    rw [scanWork,scan]
    dsimp only
    split
    next z =>
      rw [e] at z
      cases z
    next y r z =>
      rw [e] at z
      cases z
      have p : a.forks+a.count+pushWork a.stack =
          (accept a x).forks+(accept a x).count := by
        dsimp only [accept]
        rw [push_inspections a.stack a.count (.tip x),←Nat.add_assoc,
          Nat.add_right_comm a.forks a.count,Nat.add_assoc]
      rw [p]
      split
      next w => rw [e] at w;cases w
      next w => rw [e] at w;cases w;exact ih _ _

def oldWork (f : Poll S) (v : Live f) :=
  let q := (scan f v start).1.stack
  scanWork f v start 0 + finishWork q + slotsWork q

def newWork (f : Poll S) (v : Live f) :=
  let q := (scan f v start).1.stack
  scanWork f v start 0 + finishWork q

theorem exact_work (v : Live f) :
    let c := directBank f v
    newWork f v=c.merges+c.count+(c.page.height+1) ∧
    oldWork f v=newWork f v+(c.page.height+1) ∧ newWork f v<oldWork f v := by
  have p := (fed v (trace v).1).2.2
  have w : scanWork f v start 0 =
      (scan f v start).1.forks+(scan f v start).1.count :=
    scan_inspections (trace v).1 v.property start
  obtain ⟨a,b⟩ := fringe_inspections (scan f v start).1.stack
  have h : (directBank f v).page.height=levels (scan f v start).1.stack := (packed p).1
  dsimp only
  have z : oldWork f v=newWork f v+((directBank f v).page.height+1) := by
    unfold oldWork newWork
    dsimp only
    rw [h,a]
  refine ⟨?_,z,?_⟩
  · unfold newWork
    dsimp only
    rw [h,b,w]
    rfl
  rw [z]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

private def demo (ys : Tape) :=
  let v : Live pollTape := ⟨ys,(fromTape ys).stops⟩
  let b := directBank pollTape v
  (b.count,b.merges,b.roots,b.page.height,oldWork pollTape v,newWork pollTape v)
#eval [demo [],demo [RealTurn.one],demo (List.replicate 7 RealTurn.one),
  demo (List.replicate 8 RealTurn.one),demo (List.replicate 9 RealTurn.one)]

#print axioms residual
#print axioms same_cache
#print axioms same_backend
#print axioms push_inspections
#print axioms fringe_inspections
#print axioms scan_inspections
#print axioms exact_work
end TurnFlux.Pivot.Batch.Address.Online
