import MasonFiniteChoices1720
set_option autoImplicit false
namespace CoefficientPole.MasonChoiceCertificate
open MasonFiniteLattice (Row)
open MasonFiniteChoices (choices extend)

inductive Pick : List (List Row) → List Row → Prop where
  | nil : Pick [] []
  | cons {ps : List Row} {P : List (List Row)} {p : Row} {v : List Row}
      (head : p∈ps) (tail : Pick P v) : Pick (ps::P) (p::v)

private theorem prepend_iff (p : Row) (T : List (List Row)) (v : List Row) :
    v∈T.map (p::·) ↔ ∃ w,w∈T ∧ v=p::w := by
  induction T with
  | nil =>
    constructor
    · intro e
      cases e
    · intro ⟨_,e,_⟩
      cases e
  | cons w T ih =>
    constructor
    · intro E
      cases E with
      | head => exact ⟨w,.head _,rfl⟩
      | tail _ E =>
        obtain ⟨u,m,e⟩ := ih.mp E
        exact ⟨u,.tail _ m,e⟩
    · intro ⟨u,m,e⟩
      cases m with
      | head =>
        rw [e]
        exact .head _
      | tail _ m =>
        exact .tail _ (ih.mpr ⟨_,m,e⟩)

theorem extend_iff (xs : List Row) (T : List (List Row)) (v : List Row) :
    v∈extend xs T ↔ ∃ p w,p∈xs ∧ w∈T ∧ v=p::w := by
  induction xs with
  | nil =>
    constructor
    · intro e
      cases e
    · intro ⟨_,_,e,_,_⟩
      cases e
  | cons a xs ih =>
    change v∈(T.map (a::·) ++ extend xs T) ↔ _
    constructor
    · intro H
      cases List.mem_append.mp H with
      | inl L =>
        obtain ⟨w,j,e⟩ := (prepend_iff a T v).mp L
        exact ⟨a,w,.head _,j,e⟩
      | inr R =>
        obtain ⟨p,w,i,j,e⟩ := ih.mp R
        exact ⟨p,w,.tail _ i,j,e⟩
    · intro ⟨p,w,i,j,e⟩
      cases i with
      | head => exact List.mem_append.mpr (.inl ((prepend_iff a T v).mpr ⟨w,j,e⟩))
      | tail _ i => exact List.mem_append.mpr (.inr (ih.mpr ⟨p,w,i,j,e⟩))

/-- The executable enumeration accepts exactly the vectors that choose
    one admissible row in each family, in that family's original order. -/
theorem exact (P : List (List Row)) (v : List Row) :
    v∈choices P ↔ Pick P v := by
  induction P generalizing v with
  | nil =>
    constructor
    · intro H
      cases H with
      | head => exact .nil
      | tail _ H => cases H
    · intro H
      cases H
      exact .head _
  | cons ps P ih =>
    constructor
    · intro H
      obtain ⟨p,w,i,j,e⟩ := (extend_iff ps (choices P) v).mp H
      rw [e]
      exact .cons i ((ih w).mp j)
    · intro H
      cases H with
      | cons i t =>
        exact (extend_iff ps (choices P) _).mpr ⟨_,_,i,(ih _).mpr t,rfl⟩

theorem pick_length {P : List (List Row)} {v : List Row} (H : Pick P v) :
    v.length=P.length := by
  induction H with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem extend_length (ps : List Row) (T : List (List Row)) :
    (extend ps T).length=ps.length*T.length := by
  induction ps with
  | nil => exact (Nat.zero_mul _).symm
  | cons p ps ih =>
    change (T.map (p::·) ++ extend ps T).length=ps.length.succ*T.length
    rw [List.length_append,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

/-- Counts positions, so equal rows in distinct source positions are not
    silently deduplicated. Empty outer roster has exactly one empty vector. -/
theorem count (P : List (List Row)) :
    (choices P).length=P.foldr (fun ps k=>ps.length*k) 1 := by
  induction P with
  | nil => rfl
  | cons ps P ih =>
    change (extend ps (choices P)).length=ps.length*(P.foldr (fun T k=>T.length*k) 1)
    rw [extend_length,ih]

#print axioms extend_iff
#print axioms exact
#print axioms pick_length
#print axioms extend_length
#print axioms count
end CoefficientPole.MasonChoiceCertificate
