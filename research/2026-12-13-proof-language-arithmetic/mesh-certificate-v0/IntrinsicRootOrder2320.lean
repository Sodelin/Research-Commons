import LabeledRootCatalog2320
import NamedDerivativeOrder2320
set_option autoImplicit false
namespace CoefficientPole.IntrinsicRootOrder2320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open NamedRootUniquenessInterface2225 (RootAt)
open RelationalTail (Family)
open NamedGraph (Agree)
open WindowSlope (le)
open NamedDerivativeOrder2320 (derivativeRow position)
open NamedRootLabels2315 (HasLabel)

def OrderAt (p : Row) (a b : Value) (X : Family) (n : Nat) :=
  (∀ j, j<n → RootAt (derivativeRow p j) a b X) ∧ ¬ RootAt (derivativeRow p n) a b X

theorem unique {p : Row} {a b : Value} {X : Family} {m n : Nat}
    (M : OrderAt p a b X m) (N : OrderAt p a b X n) : m=n := by
  rcases Nat.lt_trichotomy m n with H|H|H
  · exact False.elim (M.2 (N.1 m H))
  · exact H
  · exact False.elim (N.2 (M.1 n H))

theorem pickOrder (r : List (List Int)) (i : Fin r.length) :
    position (NamedRootLabels2315.pick r i)=i.val := by
  induction r with
  | nil => exact i.elim0
  | cons q t I =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change position (NamedRootLabels2315.pick t j)+1 = j.val+1
      rw [I]

theorem labelOrder {p : Row} (B : Basis p.num) {a b : Value} (O : le a b)
    {X : Family} {n : Nat} (H : HasLabel B a b X n) : OrderAt p a b X n := by
  obtain ⟨i,E,L⟩ := H
  have T := NamedDerivativeOrder2320.basisOrder B (NamedRootLabels2315.pick B.rows i) O L
  have J : 1+position (NamedRootLabels2315.pick B.rows i)=n := by
    rw [pickOrder,Nat.add_comm]
    exact E
  rw [←J]
  exact T

theorem labelIffOrder {p : Row} (B : Basis p.num) {a b : Value} (O : le a b)
    {X : Family} (R : RootAt p a b X) (n : Nat) : HasLabel B a b X n ↔ OrderAt p a b X n := by
  constructor
  · exact labelOrder B O
  · intro U
    obtain ⟨m,M,_⟩ := (NamedRootLabels2315.exactLabel B O X).mp R
    have E := unique (labelOrder B O M) U
    exact E ▸ M

theorem basisIndependent {p : Row} (B C : Basis p.num) {a b : Value} (O : le a b)
    {X : Family} {m n : Nat} (M : HasLabel B a b X m) (N : HasLabel C a b X n) : m=n :=
  unique (labelOrder B O M) (labelOrder C O N)

theorem nameIndependent (p : Row) {a b : Value} (O : le a b) {X Y : Family}
    (SX : RelationalTail.Supply X) (CX : RelationalTail.Cauchy X)
    (SY : RelationalTail.Supply Y) (CY : RelationalTail.Cauchy Y)
    (E : Agree X Y) (n : Nat) : OrderAt p a b X n ↔ OrderAt p a b Y n := by
  constructor
  · intro R
    exact ⟨fun j J => RootNameCongruence2320.transport _ a b O SY CY E (R.1 j J),
      fun H => R.2 (RootNameCongruence2320.transport _ a b O SX CX ⟨E.2,E.1⟩ H)⟩
  · intro R
    exact ⟨fun j J => RootNameCongruence2320.transport _ a b O SX CX ⟨E.2,E.1⟩ (R.1 j J),
      fun H => R.2 (RootNameCongruence2320.transport _ a b O SY CY E H)⟩

theorem catalogOrder {p : Row} (B : Basis p.num) {a b : Value} {O : le a b}
    (e : LabeledRootCatalog2320.Entry B a b O) {X : Family}
    (H : LabeledRootCatalog2320.TaggedRoot e X) : OrderAt p a b X (MultiplicityLedger2315.weight e.1) :=
  labelOrder B O (LabeledRootCatalog2320.taggedLabel e H).2

#print axioms labelIffOrder
#print axioms basisIndependent
#print axioms nameIndependent
#print axioms catalogOrder
end CoefficientPole.IntrinsicRootOrder2320
