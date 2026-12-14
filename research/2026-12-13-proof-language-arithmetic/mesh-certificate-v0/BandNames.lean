import Init
set_option autoImplicit false
namespace BandNames
universe u v w

structure Rules (Q : Type u) [LT Q] [LE Q] : Prop where
  ltTrans : ∀ {a b c : Q}, a<b → b<c → a<c
  ltLeTrans : ∀ {a b c : Q}, a<b → b≤c → a<c
  leLtTrans : ∀ {a b c : Q}, a≤b → b<c → a<c
  irrefl : ∀ a : Q, ¬ a<a
  leOrRev : ∀ a b : Q, a≤b ∨ b<a
  dense : ∀ {a b : Q}, a<b → ∃ c, a<c ∧ c<b

structure Family (Q : Type u) (I : Type v) where
  low : I → Q
  high : I → Q

def Lower {Q : Type u} {I : Type v} [LT Q] (A : Family Q I) (x : Q) : Prop :=
  ∃ i, x < A.low i
def Upper {Q : Type u} {I : Type v} [LT Q] (A : Family Q I) (x : Q) : Prop :=
  ∃ i, A.high i < x
def Compatible {Q : Type u} {I : Type v} {J : Type w} [LE Q]
    (A : Family Q I) (B : Family Q J) : Prop :=
  ∀ i j, A.low i≤B.high j ∧ B.low j≤A.high i
def Located {Q : Type u} {I : Type v} [LT Q] (A : Family Q I) : Prop :=
  ∀ p q, p<q → Lower A p ∨ Upper A q

theorem apart {Q : Type u} {I : Type v} {J : Type w} [LT Q] [LE Q]
    (R : Rules Q) (A : Family Q I) (B : Family Q J) (h : Compatible A B)
    {p : Q} (l : Lower A p) (u : Upper B p) : False := by
  obtain ⟨i,hi⟩ := l
  obtain ⟨j,hj⟩ := u
  exact R.irrefl p (R.ltTrans (R.ltLeTrans hi (h i j).1) hj)

theorem located_preserves_lower {Q : Type u} {I : Type v} {J : Type w} [LT Q] [LE Q]
    (R : Rules Q) (A : Family Q I) (B : Family Q J) (cross : Compatible A B)
    (loc : Located B) (p : Q) (ha : Lower A p) : Lower B p := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨q,pq,qi⟩ := R.dense hi
  exact (loc p q pq).elim id (fun h => False.elim (apart R A B cross ⟨i,qi⟩ h))

theorem located_preserves_upper {Q : Type u} {I : Type v} {J : Type w} [LT Q] [LE Q]
    (R : Rules Q) (A : Family Q I) (B : Family Q J) (cross : Compatible A B)
    (loc : Located B) (p : Q) (ha : Upper A p) : Upper B p := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨q,iq,qp⟩ := R.dense hi
  exact (loc q p qp).elim
    (fun h => False.elim (apart R B A (fun j i => ⟨(cross i j).2,(cross i j).1⟩) h ⟨i,iq⟩)) id

-- No common discretization or named value: interval presentations
-- preserve every strict lower/upper test iff they cross-compatible.
theorem equal_name_iff {Q : Type u} {I : Type v} {J : Type w} [LT Q] [LE Q]
    (R : Rules Q) (A : Family Q I) (B : Family Q J)
    (selfA : Compatible A A) (locA : Located A) (locB : Located B) :
    (∀ p, (Lower A p ↔ Lower B p) ∧ (Upper A p ↔ Upper B p)) ↔ Compatible A B := by
  constructor
  · intro eq i j
    constructor
    · rcases R.leOrRev (A.low i) (B.high j) with h | h
      · exact h
      · obtain ⟨p,hp,hq⟩ := R.dense h
        exact False.elim (apart R A A selfA ⟨i,hq⟩ ((eq p).2.mpr ⟨j,hp⟩))
    · rcases R.leOrRev (B.low j) (A.high i) with h | h
      · exact h
      · obtain ⟨p,hp,hq⟩ := R.dense h
        exact False.elim (apart R A A selfA ((eq p).1.mpr ⟨j,hq⟩) ⟨i,hp⟩)
  · intro cross p
    have symm : Compatible B A := fun j i => ⟨(cross i j).2,(cross i j).1⟩
    exact ⟨⟨located_preserves_lower R A B cross locB p,
      located_preserves_lower R B A symm locA p⟩,
      ⟨located_preserves_upper R A B cross locB p,
      located_preserves_upper R B A symm locA p⟩⟩

#print axioms apart
#print axioms located_preserves_lower
#print axioms equal_name_iff
end BandNames
