import TurnRankMerge
set_option autoImplicit false
namespace TurnFlux.Pivot
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex)
open TurnPair (det)
variable {n i j t h : Nat} {F : Nat → Vertex} {k x y : Int} {A B C : Vertex}

def quadrant (P : Vertex) : Nat :=
  if 0≤P.num.1 then (if 0≤P.num.2 then 0 else 1)
  else (if 0≤P.num.2 then 2 else 3)

theorem quarterBound (P : Vertex) : quadrant P<4 := by
  unfold quadrant
  split <;> split <;> decide

private theorem agreeSign (g : (0≤x ↔ 0≤y)) : 0≤x*y := by
  by_cases w : 0≤x
  · exact CircleChart.nonneg w (g.mp w)
  have f {u : Int} (h : ¬0≤u) : 0≤ -u := by
    have d := negOrder (order (fun t => h (weak t)))
    rw [Int.neg_zero] at d
    exact d
  have z := CircleChart.nonneg (f w) (f (fun t => w (g.mpr t)))
  rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg,timesComm] at z
  exact z

theorem common (g : quadrant A=quadrant B) : 0≤dot A B := by
  have x (P : Vertex) : 0≤P.num.1 ↔ quadrant P<2 := by
    unfold quadrant
    by_cases b : 0≤P.num.1
    · rw [if_pos b]
      split <;> exact ⟨fun _ => by decide,fun _ => b⟩
    rw [if_neg b]
    split <;> exact ⟨fun t => False.elim (b t),fun t => False.elim ((by decide : ¬_) t)⟩
  have y (P : Vertex) : 0≤P.num.2 ↔ quadrant P=0 ∨ quadrant P=2 := by
    unfold quadrant
    by_cases b : 0≤P.num.2
    · split <;> exact ⟨fun _ => by decide,fun _ => b⟩
    split <;> exact ⟨fun t => False.elim (b t),fun t => False.elim ((by decide : ¬_) t)⟩
  have x' := x A
  have y' := y A
  rw [g] at x' y'
  have p := orderJoin (agreeSign (x'.trans (x B).symm)) (agreeSign (y'.trans (y B).symm))
  rw [Int.add_zero] at p
  exact p

theorem orient (b : UnitVertex B) (p : 0≤dot B A) (q : 0≤dot B C)
    (r : 0≤det A.num B.num) (s : 0≤det B.num C.num) : 0≤det A.num C.num := by
  have d := plucker (normal B).num A.num B.num C.num
  rw [normal_dot,normal_dot,normal_dot,show dot B B=B.den*B.den from b] at d
  have e := orderJoin (CircleChart.nonneg p s) (CircleChart.nonneg q r)
  rw [Int.add_zero,d] at e
  apply unscale (mulPos B.pos B.pos)
  rw [Int.mul_zero]
  exact e

def memberTest (F : Nat → Vertex) (t i : Nat) := decide (quadrant (F i)=t)
def first (n : Nat) (F : Nat → Vertex) (t : Nat) := chooseAt (memberTest F t) n

-- If a quadrant is empty, all padded positions use the same legal fallback.
def Belongs (n : Nat) (F : Nat → Vertex) (t i : Nat) :=
  i≤n ∧ quadrant (F i)=quadrant (F (first n F t))

theorem represented (u : i≤n) (e : quadrant (F i)=t) : quadrant (F (first n F t))=t := by
  have d : someTest (memberTest F t) n=true := some_test.mpr ⟨i,u,decide_eq_true e⟩
  exact of_decide_eq_true d

def slot (n : Nat) (F : Nat → Vertex) (t fallback i : Nat) :=
  if i≤n ∧ quadrant (F i)=t then i else fallback

theorem slot_ok (n : Nat) (F : Nat → Vertex) (t i : Nat) :
    Belongs n F t (slot n F t (first n F t) i) := by
  unfold slot
  split
  next e => exact ⟨e.1,e.2.trans (represented e.1 e.2).symm⟩
  exact ⟨choose_bound _ _,rfl⟩

theorem same (p : Belongs n F t i) (q : Belongs n F t j) : 0≤dot (F i) (F j) :=
  common (p.2.trans q.2.symm)

def before (F : Nat → Vertex) (i j : Nat) := decide (0≤det (F i).num (F j).num)

def compareAt (c : ∀ i, i≤n → UnitVertex (F i)) (t : Nat) : Sort.Rule where
  ok := Belongs n F t
  cmp := before F
  reverse := by
    intro i j _ _ e
    have z := negOrder (order (fun h => e (decide_eq_true (weak h))))
    unfold before
    apply decide_eq_true
    rw [reverse]
    rw [Int.neg_zero] at z
    exact z
  trans := by
    intro i j l p q r e f
    unfold before at *
    exact decide_eq_true (orient (c j q.1) (same q p) (same q r)
      (of_decide_eq_true e) (of_decide_eq_true f))
#print axioms common
#print axioms orient
#print axioms slot_ok
#print axioms compareAt

def block (c : ∀ i, i≤n → UnitVertex (F i)) (h t : Nat) : Sort.Result :=
  let fallback := first n F t
  Sort.sort (compareAt c t) (slot n F t fallback) h 0 0

variable {c : ∀ i, i≤n → UnitVertex (F i)}
theorem specs (c : ∀ i, i≤n → UnitVertex (F i)) (h t : Nat) :
    Sort.Spec (compareAt c t) (slot n F t (first n F t)) 0 h 0 (block c h t) :=
  Sort.sorted (slot_ok n F t) (Nat.zero_le _) h 0

theorem block_sorted (c : ∀ i, i≤n → UnitVertex (F i)) (h t : Nat) :
    Sorted n F (Sort.entry (block c h t).data) 0 (width h) := by
  have e := specs c h t
  have ok (i : Nat) (u : i<width h) : i<Sort.len (block c h t).data := by
    rw [e.count];exact u
  have valid (i : Nat) (u : i<width h) :
      Belongs n F t (Sort.entry (block c h t).data i) :=
    Sort.clean_mem e.clean (Sort.mem (ok i u))
  refine ⟨fun i _ u => (valid i u).1,?_⟩
  intro i j _ l q
  exact ⟨same (valid i (Nat.lt_trans l q)) (valid j q),
    of_decide_eq_true (Sort.ordered e.clean l (ok j q))⟩

theorem keeps (c : ∀ i, i≤n → UnitVertex (F i)) (cap : n<width h) (u : i≤n)
    (g : quadrant (F i)=t) : ∃ j, j<width h ∧ Sort.entry (block c h t).data j=i := by
  have e := specs c h t
  have z : i<0+Sort.cnt h 0 := by rw [Nat.zero_add];exact Nat.lt_of_le_of_lt u cap
  have v := e.source i (Nat.zero_le _) z
  rw [slot,if_pos (And.intro u g)] at v
  obtain ⟨j,l,q⟩ := Sort.loc v
  rw [e.count] at l
  exact ⟨j,l,q⟩

structure Cached where
  runs : Nat → Sort.Run
  tests : Nat

def store (c : ∀ i, i≤n → UnitVertex (F i)) (h : Nat) : Nat → Cached
 | 0 => ⟨fun _ => [],0⟩
 | d+1 =>
    let p := store c h d
    let b := block c h d
    ⟨fun i => if i=d then b.data else p.runs i,p.tests+b.tests⟩

theorem stored (c : ∀ i, i≤n → UnitVertex (F i)) (h : Nat) {d : Nat} (u : t<d) :
    (store c h d).runs t=(block c h t).data := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero _ u)
  | succ d ih =>
    rw [store]
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with z|z
    · rw [if_pos z,z]
    rw [if_neg (Nat.ne_of_lt z)]
    exact ih z

theorem costs (c : ∀ i, i≤n → UnitVertex (F i)) (h d : Nat) :
    (store c h d).tests≤width h*h*d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [store,Nat.mul_succ]
    exact Nat.add_le_add ih (specs c h d).tests

def rows (a : Cached) : Blocks := fun j => Sort.entry (a.runs j)

theorem index (c : ∀ i, i≤n → UnitVertex (F i)) (cap : n<width h) :
    Index n F h 4 (rows (store c h 4)) := by
  constructor
  · intro t v
    unfold rows
    rw [stored c h v]
    exact block_sorted c h t
  intro i u
  have a := quarterBound (F i)
  obtain ⟨j,v,z⟩ := keeps c cap u rfl
  refine ⟨_,j,a,v,?_⟩
  unfold rows
  rw [stored c h a];exact z

theorem unsorted (c : ∀ i, i≤n → UnitVertex (F i)) (cap : n<width h) (p : 0<k) :
    let b := store c h 4
    let ts := forest h (rows b) 4
    b.tests≤width h*h*4 ∧
    (tab k F ts (n+1)).hits≤h*4*(n+1) ∧
    (tab k F ts (n+1)).signs≤h*4*(n+1) ∧
    ((tab k F ts (n+1)).ok=true ↔ covers n k F=true) ∧
    (covers n k F=true → ∃ w, scan n k F ts=some w ∧ Stream.Receipt n k F w) :=
  ⟨costs c h 4,four_blocks c p (index c cap)⟩

#print axioms specs
#print axioms block_sorted
#print axioms keeps
#print axioms stored
#print axioms costs
#print axioms index
#print axioms unsorted

def depth : Nat → Nat
 | 0 => 1
 | n+1 =>
   let d := depth n
   if n+1<width d then d else d+1

theorem close (n : Nat) :
    n<width (depth n) ∧ width (depth n)≤n+1+n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [depth]
    split
    next e => exact ⟨e,Nat.le_trans ih.2 (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _))⟩
    next e =>
      have w := Nat.le_antisymm (Nat.le_of_not_gt e) ih.1
      rw [width,w]
      exact ⟨Nat.le_add_right _ _,Nat.le_refl _⟩

theorem scale_bound (n : Nat) : n+1<2^depth n ∧ 2^depth n≤(n+1)+(n+1) := by
  rw [←size]
  exact ⟨Nat.succ_lt_succ (close n).1,Nat.succ_le_succ (close n).2⟩

def route (c : ∀ i, i≤n → UnitVertex (F i)) := forest (depth n) (rows (store c (depth n) 4)) 4

theorem automatic (c : ∀ i, i≤n → UnitVertex (F i)) (p : 0<k) :
    (store c (depth n) 4).tests≤width (depth n)*depth n*4 ∧
    (tab k F (route c) (n+1)).hits≤depth n*4*(n+1) ∧
    (tab k F (route c) (n+1)).signs≤depth n*4*(n+1) ∧
    ((tab k F (route c) (n+1)).ok=true ↔ covers n k F=true) ∧
    (covers n k F=true → ∃ w, scan n k F (route c)=some w ∧ Stream.Receipt n k F w) :=
  unsorted c (close n).1 p

private theorem demo : ∀ i, i≤3 → UnitVertex (axes i) := by
  intro i u
  rcases up_to_3 u with rfl|rfl|rfl|rfl <;> rfl

#print axioms close
#print axioms scale_bound
#print axioms automatic

#eval ((store demo (depth 3) 4).tests,(tab 1 axes (route demo) 4).hits,
       (tab 1 axes (route demo) 4).signs,scan 3 1 axes (route demo))
end TurnFlux.Pivot

