import Init
set_option autoImplicit false

namespace TimeFreeIncidence

/-!
# Incidence, not a clock

The grid holds occurrences, their keys, and their partners. Distinct
occurrences must remain distinct even if they have the same key. No
number represents when a verifier examines an occurrence. The checker
needs neither a first occurrence nor a rule for reaching the next one.
-/

universe u v w
structure Reindex (A : Type u) (B : Type v) where
  send : A → B
  receive : B → A
  back : ∀ a, receive (send a)=a
  forth : ∀ b, send (receive b)=b

structure Match {K : Type w} {A : Type u} {B : Type v}
    (keyA : A → K) (keyB : B → K) extends Reindex A B where
  same : ∀ a, keyB (send a)=keyA a

def perKey {K : Type w} {A : Type u} {B : Type v}
    {keyA : A → K} {keyB : B → K} (m : Match keyA keyB) (k : K) :
    Reindex {a : A // keyA a=k} {b : B // keyB b=k} where
  send a := ⟨m.send a.val,(m.same a.val).trans a.property⟩
  receive b := ⟨m.receive b.val,(m.same (m.receive b.val)).symm.trans
    ((congrArg keyB (m.forth b.val)).trans b.property)⟩
  back a := Subtype.ext (m.back a.val)
  forth b := Subtype.ext (m.forth b.val)

-- Using opposite endpoint roles to orient a read is not time ordering.
-- One matched interior occurrence in each role has the exact same key.
-- This theorem works simultaneously for every key and any occurrence types.
theorem matching_is_local {K : Type w} {A : Type u} {B : Type v}
    {keyA : A → K} {keyB : B → K} (m : Match keyA keyB) :
    ∀ k (a : {a : A // keyA a=k}),
      (perKey m k).receive ((perKey m k).send a)=a :=
  fun k a => (perKey m k).back a

def carryBoundary {C : Type} {K : Type w} {A : Type u} {B : Type v}
    {keyA : A → K} {keyB : B → K} (m : Match keyA keyB) :
    Reindex (Sum C A) (Sum C B) where
  send
    | .inl c => .inl c
    | .inr a => .inr (m.send a)
  receive
    | .inl c => .inl c
    | .inr b => .inr (m.receive b)
  back
    | .inl _ => rfl
    | .inr a => congrArg Sum.inr (m.back a)
  forth
    | .inl _ => rfl
    | .inr b => congrArg Sum.inr (m.forth b)

theorem fixed_boundary {C : Type} {K : Type w} {A : Type u} {B : Type v}
    {keyA : A → K} {keyB : B → K} (m : Match keyA keyB) (c : C) :
    (carryBoundary m).send (Sum.inl c) = Sum.inl c := rfl

-- Matching edges can be checked before interpreting their contribution
-- in any particular arithmetic. It then preserves any common readout.
theorem interpretation {K : Type w} {A : Type u} {B : Type v}
    {keyA : A → K} {keyB : B → K} (m : Match keyA keyB)
    {R : Type} (observe : K → R) (a : A) :
    observe (keyB (m.send a)) = observe (keyA a) :=
  congrArg observe (m.same a)

-- End label equalities alone say nothing about a part of the receipt
-- not included in the key.
theorem endpoint_only_counterexample :
    let p := ((),false)
    let q := ((),true)
    p.1=q.1 ∧ p.2≠q.2 :=
  ⟨rfl,Bool.noConfusion⟩

#print axioms perKey
#print axioms matching_is_local
#print axioms fixed_boundary
#print axioms interpretation
#print axioms endpoint_only_counterexample
end TimeFreeIncidence
