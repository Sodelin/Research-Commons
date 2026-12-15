import GeneratedRootCoverage2310
set_option autoImplicit false
namespace CoefficientPole.MultiplicityLedger2315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonGuardBezout (intRow)
open NamedRootPanel2235 (Panel stock)
open ListDegree (coefficients diffList)
open IntegerRowArithmetic (plus product)
open IntegerSynthetic (eval)
open WindowSlope (le)
open GeneratedRootCoverage2310 (total)

theorem factorNonzero (q : List Int) (S : StockSquarefree.Squarefree q) :
    ∃ k, coefficients q k≠0 := by
  let B := IntegerPseudoEuclid.constant_bezout q (diffList q) ((ListDegree.last_exact _ _).mp S)
  match D : ListDegree.lastDegree q with
  | some n => exact ⟨n,((ListDegree.last_exact _ _).mp D).2⟩
  | none =>
    have Z := ListDegree.last_spec q
    rw [D] at Z
    have DZ : ∀ k, coefficients (diffList q) k=0 := by
      intro k
      rw [ListDegree.diff_coeff]
      change (k+1:Int)*coefficients q (k+1)=0
      rw [Z,Int.mul_zero]
    have A : eval 0 q=0 := FinitePolynomialPacking.eval_identical q [] Z 0
    have C : eval 0 (diffList q)=0 := FinitePolynomialPacking.eval_identical _ [] DZ 0
    have E := FinitePolynomialPacking.eval_identical _ _ B.exact 0
    rw [IntegerRowArithmetic.plus_eval,IntegerRowArithmetic.product_eval,
      IntegerRowArithmetic.product_eval,A,C,Int.zero_mul,Int.zero_mul,Int.zero_add] at E
    have L : eval 0 [B.stock]=B.stock := by simp [eval]
    rw [L] at E
    exact False.elim (B.live E.symm)

def rowAt {p : Row} (B : Basis p.num) (i : Fin B.rows.length) : Row :=
  intRow B.rows[i]

def weight {p : Row} {B : Basis p.num} (i : Fin B.rows.length) : Nat := i.val+1

def layer {p : Row} (B : Basis p.num) (a b : Value) (O : le a b)
    (i : Fin B.rows.length) : Panel (rowAt B i) a b :=
  match E : total (rowAt B i) a b O with
  | .finite T => T
  | .whole _ _ => False.elim (by
      have N := factorNonzero B.rows[i] (B.squarefree _ (List.getElem_mem i.isLt))
      obtain ⟨T,H,_⟩ := GeneratedRootCoverage2310.finiteWhenNonzero (rowAt B i) a b O N
      rw [E] at H
      contradiction)

def ledger {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) : List (Nat × Nat) :=
  (List.finRange B.rows.length).map (fun i => (weight (B:=B) i,stock (layer B a b O i)))

def weightedCount (M : List (Nat × Nat)) : Nat := (M.map (fun c => c.1*c.2)).sum

theorem perLayer {p : Row} (B : Basis p.num) (a b : Value) (O : le a b)
    (i : Fin B.rows.length) :
    Nonempty (FiniteRootCardinality2235.Panel (rowAt B i) a b (stock (layer B a b O i))) :=
  FiniteRootCardinality2235.fromTree _

theorem ledgerLength {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :
    (ledger B a b O).length=B.rows.length := by
  simp [ledger]

abbrev Slot {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :=
  (i : Fin B.rows.length) × (Fin (stock (layer B a b O i)) × Fin (weight (B:=B) i))

abbrev WeightedClasses {p : Row} (B : Basis p.num) (a b : Value) :=
  (i : Fin B.rows.length) × (FiniteRootCardinality2235.Classes (rowAt B i) a b × Fin (weight (B:=B) i))

private theorem finiteDependentChoice (n : Nat) (F : Fin n → Type)
    (H : ∀ i, Nonempty (F i)) : Nonempty (∀ i, F i) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0⟩
  | succ n I =>
    obtain ⟨v⟩ := H 0
    obtain ⟨g⟩ := I (fun i => F i.succ) (fun i => H i.succ)
    exact ⟨Fin.cases v g⟩

theorem weightedSlots {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :
    ∃ f : Slot B a b O → WeightedClasses B a b,
      (∀ i j, f i=f j → i=j) ∧ (∀ q, ∃ i, f i=q) := by
  obtain ⟨P⟩ := finiteDependentChoice B.rows.length _ (perLayer B a b O)
  let f : Slot B a b O → WeightedClasses B a b
    | ⟨i,j,w⟩ => ⟨i,FiniteRootCardinality2235.classes (P i) j,w⟩
  refine ⟨f,?_,?_⟩
  · rintro ⟨i,j,w⟩ ⟨i',j',w'⟩ H
    have E := congrArg Sigma.fst H
    change i=i' at E
    subst i'
    have F : (FiniteRootCardinality2235.classes (P i) j,w) =
        (FiniteRootCardinality2235.classes (P i) j',w') := by
      exact eq_of_heq (Sigma.mk.inj H).2
    have J := (FiniteRootCardinality2235.bijective (P i)).1 _ _ (congrArg Prod.fst F)
    have W := congrArg Prod.snd F
    change w=w' at W
    subst j' w'
    rfl
  · rintro ⟨i,q,w⟩
    obtain ⟨j,J⟩ := (FiniteRootCardinality2235.bijective (P i)).2 q
    exact ⟨⟨i,j,w⟩, congrArg (fun z => (⟨i,(z,w)⟩ : WeightedClasses B a b)) J⟩

def expanded (M : List (Nat × Nat)) : List Unit :=
  M.flatMap (fun c => List.replicate (c.1*c.2) ())

theorem weightedLength (M : List (Nat × Nat)) : (expanded M).length=weightedCount M := by
  simp only [expanded,weightedCount,List.length_flatMap,List.length_replicate]

#print axioms weightedSlots
#print axioms weightedLength
def computedLedger (p : Row) (a b : Value) (O : le a b) : Option (List (Nat × Nat)) :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ _ => none
  | .nonzero _ _ B _ => some (ledger B a b O)

private def fixture : Row := ⟨[1,1,-2,-2,1,1],1,by decide⟩
open MovingWindow (atom)
#eval computedLedger fixture (atom (-2)) (atom 2) (by decide)
#eval (computedLedger fixture (atom 0) (atom 1) (by decide)).map weightedCount
#eval (computedLedger fixture (atom (-1)) (atom (-1)) (by decide)).map weightedCount
#print axioms computedLedger
#print axioms factorNonzero
#print axioms layer
#print axioms perLayer
#print axioms ledgerLength
end CoefficientPole.MultiplicityLedger2315
