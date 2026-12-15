import TurnAddressSort
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {n i j t h d m : Nat} {F : Nat → Vertex} {k : Int}
variable {A S : Type}

-- Count one decision per visited internal address fork. Every logical
-- predecessor read takes a full path, including defaulted addresses.
def answer (n : Nat) (a : Bank (Option Nat) d) (j : Nat) :=
  let v := fetch a j
  (if j≤n then v.1.getD 0 else 0,v.2)

def weigh (n : Nat) (k : Int) (F : Nat → Vertex) (a : Bank (Option Nat) d) :
    {A : Type} → {h r : Nat} → Meter.Prog A h r → (A × Nat × Nat) × Nat
  | _,_,_,.ret x => ((x,0,0),0)
  | _,_,_,.probe i j g =>
    let y := weigh n k F a (g (checkHit k (F i) (F j)))
    ((y.1.1,y.1.2.1+1,y.1.2.2),y.2)
  | _,_,_,.read j g =>
    let v := answer n a j
    let y := weigh n k F a (g v.1)
    ((y.1.1,y.1.2.1,y.1.2.2+1),y.2+v.2)
  | _,_,_,.bind p g =>
    let x := weigh n k F a p
    let y := weigh n k F a (g x.1.1)
    ((y.1.1,x.1.2.1+y.1.2.1,x.1.2.2+y.1.2.2),x.2+y.2)

theorem weighed {r : Nat} {a : Bank (Option Nat) d} {t : Table}
    (e : ∀ i, i≤n → fetch a i=(t.atRow i,d)) (p : Meter.Prog A h r) :
    let v := Meter.counted k F (pred n t) p
    weigh n k F a p=(v,d*v.2.2) := by
  induction p with
  | ret => rfl
  | probe i j g ih =>
    rw [weigh,ih]; rfl
  | read j g ih =>
    have f : answer n a j=(pred n t j,d) := by
      unfold answer pred
      dsimp only
      by_cases u : j≤n
      · rw [e j u]
      rw [if_neg u,if_neg u,steps]
    rw [weigh,f,ih]
    dsimp only
    rw [Meter.counted]
    dsimp only
    rw [Nat.mul_succ]
  | bind p g ip ig =>
    rw [weigh,ip,ig]
    dsimp only
    rw [Meter.counted]
    dsimp only
    rw [Nat.mul_add]

def settle (n : Nat) (k : Int) (F : Nat → Vertex) (a : Fill (Option Nat) Stats d) :
    (Option Panel × Nat × Nat) × Nat :=
  if a.state.ok then
    let r := weigh n k F a.bank (Meter.anchor n)
    let s := weigh n k F a.bank (Meter.pass r.1.1 (n+1))
    ((Meter.extract s.1.1,r.1.2.1+s.1.2.1,r.1.2.2+s.1.2.2),r.2+s.2)
  else ((none,0,0),0)

theorem settled (n : Nat) (k : Int) (F : Nat → Vertex) (ts : Forest h d) :
    let v := finish n k F (tab k F ts (n+1))
    settle n k F (rowsAt n k F ts)=(v,depth n*v.2.2) := by
  obtain ⟨_,_,e,p⟩ := rows_ok n k F ts
  unfold settle finish
  dsimp only
  rw [e]
  dsimp only [stats]
  split
  · rw [weighed p,weighed p]
    dsimp only
    rw [Nat.mul_add (depth n)]
  rfl


structure Audit where
  report : Report
  packed : Nat
  transitions : Nat
  forks : Nat
  tagSteps : Nat
  predSteps : Nat
  deriving Repr

def direct (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) (h : Nat) : Audit :=
  let a := fill (n+1) 0 (mark F) h 0 ⟨0,0,0,0⟩
  let b := groups c a (schedule h).1 4
  let t := load b.1 h 4
  let v := fill (n+1) none (record k F t.1) h 0 ⟨true,0,0⟩
  let w := settle n k F v
  ⟨⟨w.1.1,2*a.calls,b.1.tests,v.state.hits+w.1.2.1,v.state.signs,w.1.2.2⟩,
   t.2,a.calls+v.calls,a.forks+v.forks,b.2,w.2⟩

def solveFast (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) := direct c k (plan n).1

theorem precise (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) :
    let h := depth n
    let w := width h
    solveFast c k=⟨solve c k,w*4,n+1+(n+1),w+w,w*h*4,h*(solve c k).reads⟩ := by
  rw [solveFast,planned]
  dsimp only
  unfold direct
  dsimp only
  rw [groups_ok]
  dsimp only
  rw [show fill (n+1) 0 (mark F) (depth n) 0 ⟨0,0,0,0⟩=tags n F from rfl]
  rw [build_ok c _ (Nat.le_refl _)]
  have y (ts : Forest (depth n) 4) : fill (n+1) none (record k F ts) (depth n) 0 ⟨true,0,0⟩=rowsAt n k F ts := rfl
  rw [y]
  rw [settled]
  dsimp only
  rw [(rows_ok _ _ _ _).1,(rows_ok _ _ _ _).2.1,(rows_ok _ _ _ _).2.2.1,
     (tags_ok n F).1,(tags_ok n F).2.1,(load_eq _ _ _).1,(load_eq _ _ _).2]
  unfold solve
  dsimp only
  rw [count]
  rfl


-- Address decisions only. F remains an input oracle; no claim about its
-- representation, arithmetic bit complexity, allocation, or wall time.
theorem decisions (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) :
    let h := depth n
    let z := solveFast c k
    z.tagSteps+z.predSteps ≤ (n+1+n)*h*4+h*(n+(n+1)) := by
  dsimp only
  rw [precise]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (close n).2))
    (Nat.mul_le_mul_left _ (budget c k).2.2.2.2.2)

theorem solves (c : ∀ i, i≤n → UnitVertex (F i)) (p : 0<k) :
    (covers n k F=true ↔ ∃ w, (solveFast c k).report.result=some w) ∧
    ∀ w, (solveFast c k).report.result=some w → Stream.Receipt n k F w := by
  rw [precise]
  exact exact_result c p

private theorem demo : ∀ i, i≤3 → UnitVertex (axes i) := by
  intro i u
  rcases up_to_3 u with rfl|rfl|rfl|rfl <;> rfl

#print axioms decisions
#print axioms solves
#eval solveFast demo 1
#eval solveFast (n:=2) (F:=axes) (fun i h => demo i (Nat.le_succ_of_le h)) 1
#print axioms weighed
#print axioms settled
#print axioms precise
end TurnFlux.Pivot.Batch.Address
