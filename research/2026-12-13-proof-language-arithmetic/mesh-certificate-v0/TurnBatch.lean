import TurnAutoIndex
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch
open CircleChart (Vertex UnitVertex)
variable {n i j t h d : Nat} {F : Nat → Vertex} {k : Int}

structure Classes where
  tag : Nat → Nat
  last : Nat → Nat
  probes : Nat

-- One input pass; cached tags and representatives, default label 0.
def classify (F : Nat → Vertex) : Nat → Classes
  | 0 => ⟨fun _ => 0,fun _ => 0,0⟩
  | m+1 =>
    let a := classify F m
    let q := quadrant (F m)
    ⟨(fun i => if i=m then q else a.tag i),
      (fun t => if q=t then m else a.last t),a.probes+2⟩

theorem count (F : Nat → Vertex) (m : Nat) : (classify F m).probes=2*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [classify,Nat.mul_succ];exact congrArg (·+2) ih

theorem lookup (e : i<n) : (classify F n).tag i=quadrant (F i) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ e)
  | succ n ih =>
    rw [classify]
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with b|b
    · rw [if_pos b,b]
    rw [if_neg (Nat.ne_of_lt b)]
    exact ih b

theorem last (F : Nat → Vertex) (t n : Nat) :
    (classify F n).last t=search (memberTest F t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [classify,search]
    dsimp only
    by_cases e : quadrant (F n)=t
    · rw [if_pos e,if_pos (show memberTest F t n=true from decide_eq_true e)]
    rw [if_neg e,if_neg (show ¬memberTest F t n=true from fun w => e (of_decide_eq_true w))]
    exact ih

def src (n : Nat) (a : Classes) (t i : Nat) :=
  if i≤n then (if a.tag i=t then i else a.last t) else a.last t

theorem source (F : Nat → Vertex) (n t i : Nat) :
    src n (classify F (n+1)) t i=slot n F t (first n F t) i := by
  unfold src slot first chooseAt
  rw [last]
  by_cases e : i≤n
  · rw [if_pos e,lookup (Nat.succ_le_succ e)]
    by_cases g : quadrant (F i)=t
    · rw [if_pos g,if_pos (And.intro e g)]
    rw [if_neg g,if_neg (fun u => g u.2)]
  rw [if_neg e,if_neg (fun u => e u.1)]

theorem congr_sort (r : Sort.Rule) (f g : Nat → Nat) (e : ∀ i, f i=g i) (h a b : Nat) :
    Sort.sort r f h a b=Sort.sort r g h a b := by
  induction h generalizing a b with
  | zero =>
    cases a
    · rfl
    rw [Sort.sort,Sort.sort,e]
  | succ h ih =>
    rw [Sort.sort,Sort.sort,ih,ih]

def build (c : ∀ i, i≤n → UnitVertex (F i)) (a : Classes) (h : Nat) : Nat → Cached
 | 0 => ⟨fun _ => [],0⟩
 | d+1 =>
   let p := build c a h d
   let b := Sort.sort (compareAt c d) (src n a d) h 0 0
   ⟨fun i => if i=d then b.data else p.runs i,p.tests+b.tests⟩

theorem equiv (c : ∀ i, i≤n → UnitVertex (F i)) (h d : Nat) :
    build c (classify F (n+1)) h d=store c h d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [build,store,ih,congr_sort _ _ _ (source F n d)]
    rfl

#print axioms count
#print axioms lookup
#print axioms last
#print axioms source
#print axioms congr_sort
#print axioms equiv

def finish (n : Nat) (k : Int) (F : Nat → Vertex) (b : Table) : Option Panel × Nat × Nat :=
  if b.ok then
    let f := pred n b
    let a := Meter.counted k F f (Meter.anchor n)
    let v := Meter.counted k F f (Meter.pass a.1 (n+1))
    (Meter.extract v.1,a.2.1+v.2.1,a.2.2+v.2.2)
  else (none,0,0)

theorem extract (n : Nat) (k : Int) (F : Nat → Vertex) (ts : Forest h d) :
    let e := finish n k F (tab k F ts (n+1))
    e.1=scan n k F ts ∧ e.2.1≤10*(n+1) ∧ e.2.2≤n+(n+1) := by
  dsimp only
  unfold finish scan
  dsimp only
  split
  · let f := pred n (tab k F ts (n+1))
    obtain ⟨d,w,z⟩ := Meter.meter (k:=k) (F:=F) f (Meter.anchor n)
    obtain ⟨g,p,q⟩ := Meter.meter (k:=k) (F:=F) f
      (Meter.pass (Meter.counted k F f (Meter.anchor n)).1 (n+1))
    have l := Nat.add_le_add w p
    rw [Nat.zero_add] at l
    refine ⟨?_,l,Nat.add_le_add z q⟩
    unfold f at d
    dsimp only
    rw [d]
    rw [d] at g
    unfold f at g
    exact congrArg Meter.extract g
  exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

structure Report where
  result : Option Panel
  signs : Nat
  orientations : Nat
  hits : Nat
  dots : Nat
  reads : Nat
  deriving Repr

def solve (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) : Report :=
  let a := classify F (n+1)
  let h := depth n
  let b := build c a h 4
  let ts := forest h (rows b) 4
  let cache := tab k F ts (n+1)
  let e := finish n k F cache
  ⟨e.1,a.probes,b.tests,cache.hits+e.2.1,cache.signs,e.2.2⟩

theorem budget (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) :
    let r := solve c k
    let h := depth n
    r.result=scan n k F (route c) ∧
    r.signs=2*(n+1) ∧ r.orientations≤width h*h*4 ∧
    r.hits≤h*4*(n+1)+10*(n+1) ∧
    r.dots≤h*4*(n+1) ∧ r.reads≤n+(n+1) := by
  have p := totals (k:=k) (F:=F) (route c) (n+1)
  obtain ⟨x,y,z⟩ := extract n k F (route c)
  unfold solve
  dsimp only
  rw [equiv]
  exact ⟨x,count _ _,costs _ _ _,Nat.add_le_add p.1 y,Nat.le_trans p.2 p.1,z⟩

theorem exact_result (c : ∀ i, i≤n → UnitVertex (F i)) (p : 0<k) :
    (covers n k F=true ↔ ∃ w, (solve c k).result=some w) ∧
    ∀ w, (solve c k).result=some w → Stream.Receipt n k F w := by
  rw [(budget c k).1]
  have a := (automatic c p).2.2.2
  have b : ∀ w, scan n k F (route c)=some w → covers n k F=true := by
    intro w t
    unfold scan at t
    dsimp only at t
    split at t
    next e => exact a.1.mp e
    contradiction
  refine ⟨⟨fun g => (a.2 g).imp fun _ e => e.1,fun ⟨w,t⟩ => b w t⟩,?_⟩
  intro w t
  obtain ⟨v,e,r⟩ := a.2 (b w t)
  have u := Option.some.inj (e.symm.trans t)
  subst v
  exact r

private theorem demo : ∀ i, i≤3 → UnitVertex (axes i) := by
  intro i u
  rcases up_to_3 u with rfl|rfl|rfl|rfl <;> rfl
#print axioms extract
#print axioms budget
#print axioms exact_result
#eval solve demo 1
#eval solve (n:=2) (F:=axes) (fun i h => demo i (Nat.le_succ_of_le h)) 1
end TurnFlux.Pivot.Batch
