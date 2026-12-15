import TurnCacheRows
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {n i j t h d m : Nat} {F : Nat → Vertex} {k : Int}
variable {A S : Type}

-- Computing depth by repeatedly reevaluating a recursive width definition
-- is unnecessary: carry the current span along the scan.
def plan : Nat → Nat × Nat
  | 0 => (1,1)
  | m+1 =>
    let z := plan m
    if m+1<z.2 then z else (z.1+1,z.2+1+z.2)

theorem planned (n : Nat) : plan n=(depth n,width (depth n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [plan,ih,depth]
    dsimp only
    split <;> rfl

-- Cascade holds one left span per level. Reused at all nodes on that level.
inductive Schedule : Nat → Type where
  | zero : Schedule 0
  | more {h} : Nat → Schedule h → Schedule (h+1)

def schedule : (h : Nat) → Schedule h × Nat
  | 0 => (.zero,0)
  | h+1 =>
    let t := schedule h
    (.more (t.2+1) t.1,t.2+1+t.2)

theorem span (h : Nat) : (schedule h).2=width h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [schedule,width];dsimp only;rw [ih]

def leafAt (n : Nat) (c : Fill Nat Registers d) (t i : Nat) : Nat × Nat :=
  let v := fetch c.bank i
  let r := pick c.state t
  (if i≤n then (if v.1=t then i else r) else r,v.2)

def arrange (n : Nat) (c : Fill Nat Registers d) (t : Nat) (r : Sort.Rule) :
    {h : Nat} → Schedule h → Nat → Nat → Sort.Result × Nat
  | _,.zero,0,_ => (⟨[],0⟩,0)
  | _,.zero,_+1,i =>
    let v := leafAt n c t i
    (⟨[v.1],0⟩,v.2)
  | _,.more span s,u,i =>
    let l := arrange n c t r s 1 i
    let p := arrange n c t r s u (i+span)
    (Sort.combine r l.1 p.1,l.2+p.2)

theorem ordered (n : Nat) (c : Fill Nat Registers d) (t : Nat) (r : Sort.Rule)
    (h i u : Nat) (v : u≤1) :
    arrange n c t r (schedule h).1 u i =
      (Sort.sort r (src n (view c) t) h u i,Sort.cnt h u*d) := by
  induction h generalizing i u with
  | zero =>
    cases u with
    | zero =>
      rw [show Sort.cnt 0 0=0 from rfl,Nat.zero_mul]
      rfl
    | succ u =>
      have a := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ v)
      subst u
      rw [show Sort.cnt 0 1=1 from rfl,Nat.one_mul]
      exact Prod.ext rfl (steps c.bank i)
  | succ h ih =>
    rw [schedule]
    dsimp only
    rw [arrange,span,ih i 1 (Nat.le_refl _),ih _ u v,Sort.sort,Sort.splitCount,Sort.distribute]
    rfl

def groups (c : ∀ i, i≤n → UnitVertex (F i)) (a : Fill Nat Registers h) (s : Schedule h) :
    Nat → Cached × Nat
  | 0 => (⟨fun _ => [],0⟩,0)
  | d+1 =>
    let p := groups c a s d
    let b := arrange n a d (compareAt c d) s 0 0
    (⟨fun j => if j=d then b.1.data else p.1.runs j,p.1.tests+b.1.tests⟩,p.2+b.2)

theorem groups_ok (c : ∀ i, i≤n → UnitVertex (F i)) (a : Fill Nat Registers h) (d : Nat) :
    groups c a (schedule h).1 d=(build c (view a) h d,width h*h*d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [groups,ih,ordered _ _ _ _ _ _ _ (Nat.zero_le _),build,Nat.mul_succ]
    rfl

#print axioms planned
#print axioms span
#print axioms ordered
#print axioms groups_ok
end TurnFlux.Pivot.Batch.Address
