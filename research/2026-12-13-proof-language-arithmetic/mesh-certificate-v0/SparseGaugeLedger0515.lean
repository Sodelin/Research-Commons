import PairwiseGauge0510
set_option autoImplicit false
namespace CoefficientPole.SparseGaugeLedger0515
open CoefficientPole.PairwiseGauge0510 (GroupLaw)
universe u v
variable {I : Type u} {G : Type v} (L : GroupLaw G)

/-- Edges are observations of relative transport, not hidden vertex
    coordinates. They may be oriented and need not form a complete graph. -/
def Edge := I → I → G → Prop

inductive Trail (E : I → I → G → Prop) (o : I) : I → G → Prop where
  | start : Trail E o o L.unit
  | step {i j a b} : Trail E o i a → E i j b → Trail E o j (L.mul a b)

def Covered (E : I → I → G → Prop) (o : I) : Prop :=
  ∀ i, ∃ a, Trail L E o i a

def Consistent (E : I → I → G → Prop) (o : I) : Prop :=
  ∀ i a b, Trail L E o i a → Trail L E o i b → a=b

def SingleValued (P : I → G → Prop) : Prop :=
  ∀ i a b, P i a → P i b → a=b

def Obeys (E : I → I → G → Prop) (P : I → G → Prop) : Prop :=
  ∀ i j a b, P i a → E i j b → P j (L.mul a b)

theorem least {E : I → I → G → Prop} {o : I} {P : I → G → Prop}
    (O : P o L.unit) (C : Obeys L E P) {i : I} {a : G}
    (T : Trail L E o i a) : P i a := by
  induction T with
  | start => exact O
  | step T E I => exact C _ _ _ _ I E

/-- Reconstructs a total single-valued relation, not a globally
    selected path/function. With coverage and agreement of all paths,
    any admitted walk supplies the same reading. -/
theorem relationReadout {E : I → I → G → Prop} {o : I}
    (C : Covered L E o) (S : Consistent L E o) :
    (∀ i, ∃ a, Trail L E o i a) ∧ SingleValued (Trail L E o) ∧
      Trail L E o o L.unit ∧ Obeys L E (Trail L E o) :=
  ⟨C,S,.start,fun _ _ _ _ T H => .step T H⟩

theorem edgeReadout {E : I → I → G → Prop} {o i j : I} {a b c : G}
    (S : Consistent L E o) (I : Trail L E o i a)
    (J : Trail L E o j b) (K : E i j c) : L.mul a c=b :=
  S j _ _ (.step I K) J

theorem unique {E : I → I → G → Prop} {o : I} {P : I → G → Prop}
    (C : Covered L E o) (O : P o L.unit) (R : Obeys L E P)
    (S : SingleValued P) (i : I) (a : G) : P i a ↔ Trail L E o i a := by
  constructor
  · intro P0
    obtain ⟨b,T⟩ := C i
    have H := S i a b P0 (least L O R T)
    rw [H]
    exact T
  · exact least L O R

/-- Two conflicting paths already refute all normalized placements,
    including placers not specified as coordinate functions. -/
theorem obstruction {E : I → I → G → Prop} {o i : I} {a b : G}
    (A : Trail L E o i a) (B : Trail L E o i b) (N : a≠b) :
    ¬∃ P : I → G → Prop, P o L.unit ∧ Obeys L E P ∧ SingleValued P := by
  rintro ⟨P,O,R,S⟩
  exact N (S i a b (least L O R A) (least L O R B))

/-- Any nonidentity return along a loop is a particular localizable
    obstruction; the empty return fixes the identity at the anchor. -/
theorem badReturn {E : I → I → G → Prop} {o : I} {a : G}
    (A : Trail L E o o a) (N : a≠L.unit) :
    ¬∃ P : I → G → Prop, P o L.unit ∧ Obeys L E P ∧ SingleValued P :=
  obstruction L A .start N

#print axioms edgeReadout
#print axioms unique
#print axioms badReturn
end CoefficientPole.SparseGaugeLedger0515

