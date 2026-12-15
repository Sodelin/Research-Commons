import DirectMonotoneCell2245
import FiniteRootCardinality2235
set_option autoImplicit false
namespace CoefficientPole.MonotoneRootChain2250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open NamedRootPanel2235 (Panel stock)
open DirectMonotoneCell2245 (Monotone direct)

def crosses (p : Row) (a b : Value) : Bool :=
  decide (((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0))

/-- A finite sequence of checked monotone cells in the original rational
    coordinates. Only internal seam reads are required to be nonzero. -/
inductive Chain (p : Row) : Value → Value → Type where
  | last {a b} : le a b → Monotone p a b → Chain p a b
  | prepend {a q b} : le a q → le q b → Monotone p a q →
      (read p q).v≠0 → Chain p q b → Chain p a b

def cells {p : Row} {a b : Value} (C : Chain p a b) : Nat :=
  match C with
  | .last _ _ => 1
  | .prepend _ _ _ _ Q => 1+cells Q

def readCount {p : Row} {a b : Value} (C : Chain p a b) : Nat :=
  match C with
  | .last _ _ => if crosses p a b then 1 else 0
  | .prepend (q:=q) _ _ _ _ Q => (if crosses p a q then 1 else 0)+readCount Q

def compile {p : Row} {a b : Value} (C : Chain p a b) : Panel p a b :=
  match C with
  | .last O M => direct _ _ _ O M
  | .prepend L R M N Q =>
    NamedRootPointPanel2235.pointSplit L R N (direct _ _ _ L M) (compile Q)

private theorem readCell (p : Row) (a b : Value) (O : le a b) (M : Monotone p a b) :
    stock (direct p a b O M) = if crosses p a b then 1 else 0 := by
  rw [DirectMonotoneCell2245.exactEndpointCount]
  unfold crosses
  by_cases S : ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0)
  · simp [S]
  · simp [S]

theorem exactRead {p : Row} {a b : Value} (C : Chain p a b) :
    stock (compile C) = readCount C := by
  induction C with
  | last O M => exact readCell _ _ _ O M
  | prepend L R M N Q I =>
    simp only [compile,NamedRootPointPanel2235.pointSplit,stock,readCount,I]
    rw [readCell]

theorem budget {p : Row} {a b : Value} (C : Chain p a b) : readCount C ≤ cells C := by
  induction C with
  | last => unfold readCount cells; split <;> decide
  | prepend L R M N Q I =>
    dsimp only [readCount,cells]
    exact Nat.add_le_add (by split <;> decide) I

theorem exactCensus {p : Row} {a b : Value} (C : Chain p a b) :
    Nonempty (FiniteRootCardinality2235.Panel p a b (readCount C)) := by
  rw [← exactRead C]
  exact FiniteRootCardinality2235.fromTree (compile C)

def crossNum (x y : Int) : Nat :=
  if (x≤0 ∧ 0≤y) ∨ (0≤x ∧ y≤0) then 1 else 0

/-- Each internal numerator is bound once and shared across its two tests.
    Proof-only monotonicity and seam terms do not enter the counter. -/
def cachedFrom {p : Row} {a b : Value} (C : Chain p a b) (current : Int) : Nat :=
  match C with
  | .last _ _ => crossNum current (read p b).v
  | .prepend (q:=q) _ _ _ _ Q =>
    let atSeam := (read p q).v
    crossNum current atSeam+cachedFrom Q atSeam

def cachedCount {p : Row} {a b : Value} (C : Chain p a b) : Nat :=
  cachedFrom C (read p a).v

private theorem crossEq (p : Row) (a b : Value) :
    crossNum (read p a).v (read p b).v = if crosses p a b then 1 else 0 := by
  unfold crossNum crosses
  by_cases H : ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0) <;> simp [H]

theorem cachedEq {p : Row} {a b : Value} (C : Chain p a b) :
    cachedCount C = readCount C := by
  unfold cachedCount
  induction C with
  | last => exact crossEq _ _ _
  | prepend _ _ _ _ _ I =>
    simp only [cachedFrom,readCount,I]
    rw [crossEq]

theorem cachedCensus {p : Row} {a b : Value} (C : Chain p a b) :
    Nonempty (FiniteRootCardinality2235.Panel p a b (cachedCount C)) := by
  rw [cachedEq]
  exact exactCensus C

theorem zeroIff {p : Row} {a b : Value} (C : Chain p a b) :
    cachedCount C = 0 ↔ ¬ PolynomialDecisionNamed2200.NamedRoot p a b := by
  rw [cachedEq,← exactRead]
  exact NamedRootPanel2235.zeroCount (compile C)

#print axioms cachedEq
#print axioms cachedCensus
#print axioms zeroIff
#print axioms exactRead
#print axioms budget
#print axioms exactCensus
end CoefficientPole.MonotoneRootChain2250
