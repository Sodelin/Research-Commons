import TurnAddressSolve
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {n i j t h d m : Nat} {F : Nat → Vertex} {k : Int}
variable {A S : Type}
variable {G : Nat → Vertex} {r u a b l : Nat} {ts : Forest h d}

def EqualOn (n : Nat) (F G : Nat → Vertex) := ∀ j, j≤n → F j=G j

private theorem member_eq (e : EqualOn n F G) (v : m≤n+1) :
    search (memberTest F t) m=search (memberTest G t) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [search,search,ih (Nat.le_of_succ_le v)]
    unfold memberTest
    rw [e m (Nat.le_of_succ_le_succ v)]

theorem slot_eq (e : EqualOn n F G) (t i : Nat) :
    slot n F t (first n F t) i=slot n G t (first n G t) i := by
  unfold slot first chooseAt
  rw [member_eq e (Nat.le_refl _)]
  by_cases v : i≤n
  · rw [e i v]
  rw [if_neg (fun g => v g.1),if_neg (fun g => v g.1)]

variable {c : ∀ i, i≤n → UnitVertex (F i)} {p : ∀ i, i≤n → UnitVertex (G i)}

theorem merge_eq (e : EqualOn n F G) {L R : Sort.Run}
    (x : Sort.Clean (compareAt c t) L) (y : Sort.Clean (compareAt c t) R) (z : Nat) :
    Sort.merge (compareAt c t) z L R=Sort.merge (compareAt p t) z L R := by
  induction z generalizing L R with
  | zero => rfl
  | succ z ih =>
    cases L with
    | nil => rfl
    | cons i L =>
      cases R with
      | nil => rfl
      | cons j R =>
        have h : (compareAt c t).cmp i j=(compareAt p t).cmp i j := by
          change before F i j=before G i j
          unfold before
          rw [e i x.1.1,e j y.1.1]
        rw [Sort.merge,Sort.merge,h]
        split
        · rw [ih x.2.1 y]
        rw [ih x y.2.1]

theorem rank_eq (e : EqualOn n F G) (c : ∀ i, i≤n → UnitVertex (F i))
    (p : ∀ i, i≤n → UnitVertex (G i)) (t h u i : Nat) (v : u≤1) :
    Sort.sort (compareAt c t) (slot n F t (first n F t)) h u i=
    Sort.sort (compareAt p t) (slot n G t (first n G t)) h u i := by
  rw [←congr_sort _ _ _ (slot_eq e t)]
  induction h generalizing u i with
  | zero => cases u <;> rfl
  | succ h ih =>
    rw [Sort.sort,Sort.sort,←ih 1 i (Nat.le_refl _),←ih _ _ v]
    unfold Sort.combine
    have s (i u : Nat) (b : u≤1) :=
      (Sort.sorted (r:=compareAt c t) (slot_ok n F t) b h i).clean
    rw [merge_eq (p:=p) e (s i 1 (Nat.le_refl _)) (s _ _ v)]

theorem store_eq (e : EqualOn n F G) (c : ∀ i, i≤n → UnitVertex (F i))
    (p : ∀ i, i≤n → UnitVertex (G i)) (h d : Nat) :
    store c h d=store p h d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have w : block c h d=block p h d := rank_eq e c p d h 0 0 (Nat.zero_le _)
    rw [store,store,ih,w]

theorem seek_eq (e : EqualOn n F G) {q : Tree h} (o : Ordered n F q)
    (P : Vertex) (k : Int) : seek k F P q=seek k G P q := by
  induction q with
  | leaf => rfl
  | node l b r f g => rw [seek,seek,e b o.1,f o.2.1,g o.2.2.1]

theorem probe_eq (e : EqualOn n F G) (v : Ready n F ts) (P : Vertex) (k : Int) :
    probe k F P ts=probe k G P ts := by
  induction ts with
  | nil => rfl
  | cons t s ih => rw [probe,probe,seek_eq e v.1,ih v.2]

theorem table_eq (e : EqualOn n F G) (v : Ready n F ts) (w : m≤n+1) :
    tab k F ts m=tab k G ts m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tab,tab,ih (Nat.le_of_succ_le w),e m (Nat.le_of_succ_le_succ w),probe_eq e v]

#print axioms slot_eq
#print axioms merge_eq
#print axioms rank_eq
#print axioms store_eq
#print axioms seek_eq
#print axioms probe_eq
#print axioms table_eq
end TurnFlux.Pivot.Batch.Address
