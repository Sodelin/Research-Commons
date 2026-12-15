import ComputedSingularityCatalog2345
import IntrinsicRootOrder2320
set_option autoImplicit false
namespace CoefficientPole.ResidualPoleOrderCatalog2350
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (le)
open RelationalTail (Family)
open NamedGraph (Agree)
open IntegerPseudoEuclid (Live)
open NamedRootUniquenessInterface2225 (RootAt)
open RationalReduction2325 (Result reduce residualDen residualNum)
open IntrinsicRootOrder2320 (OrderAt)
open LabeledRootCatalog2320 (TaggedRoot)
open MultiplicityLedger2315 (weight)
open FiniteRootCardinality2235 (Classes Root rootSetoid)

theorem residualLive {p q : Row} (R : Result p q) (Q : Live q.num) :
    Live (residualDen R).num := by
  let D := StockQuotientDegree.recover (MasonLiteralRationalLcm.toStocked R.denominator) Q
  refine ⟨D.quotient,?_⟩
  intro Z
  apply D.quotientExact.2
  change ListDegree.coefficients (IntegerRowArithmetic.scale q.den (residualDen R).num) D.quotient = 0
  rw [IntegerRowArithmetic.scale_coeff,Z,Int.mul_zero]

def basis (p q : Row) (Q : Live q.num) : MasonRawMultiplicityBasis.Basis (residualDen (reduce p q Q)).num :=
  OriginalRootReduction2340.basisFromLive _ (residualLive (reduce p q Q) Q)

abbrev Entry (p q : Row) (Q : Live q.num) (a b : Value) (O : le a b) :=
  LabeledRootCatalog2320.Entry (basis p q Q) a b O

def display (p q : Row) (Q : Live q.num) (a b : Value) (O : le a b) :
    List (Nat × (Value × Value)) :=
  LabeledRootCatalog2320.display (basis p q Q) a b O

def PoleOrder {p q : Row} (R : Result p q) (a b : Value) (X : Family) (n : Nat) : Prop :=
  RootAt q a b X ∧ 0<n ∧ OrderAt (residualDen R) a b X n ∧ ¬RootAt (residualNum R) a b X

def retained (p q : Row) (Q : Live q.num) : Row :=
  SingularitySupportCatalog2345.retainedRow q Q (residualDen (reduce p q Q))

theorem retainedIff (p q : Row) (Q : Live q.num) {a b : Value} (O : le a b) {X : Family} :
    RootAt (retained p q Q) a b X ↔ RootAt (residualDen (reduce p q Q)) a b X :=
  (SingularitySupportCatalog2345.retained_iff q Q _ O).trans ⟨fun H => H.2,
    fun H => ⟨(RationalReduction2325.retained (reduce p q Q) O H).1,H⟩⟩

theorem tagged {p q : Row} {Q : Live q.num} {a b : Value} {O : le a b}
    (e : Entry p q Q a b O) {X : Family} (E : TaggedRoot e X) :
    RootAt (retained p q Q) a b X ∧ PoleOrder (reduce p q Q) a b X (weight e.1) := by
  have D := (LabeledRootCatalog2320.taggedLabel e E).1
  have H := RationalReduction2325.retained (reduce p q Q) O D
  exact ⟨(retainedIff p q Q O).mpr D,H.1,Nat.zero_lt_succ _,IntrinsicRootOrder2320.catalogOrder _ e E,H.2⟩

theorem covers (p q : Row) (Q : Live q.num) {a b : Value} (O : le a b) {X : Family}
    (H : RootAt (retained p q Q) a b X) :
    ∃ e : Entry p q Q a b O, TaggedRoot e X ∧
      (weight e.1,LabeledRootCatalog2320.bounds e) ∈ display p q Q a b O :=
  LabeledRootCatalog2320.displayComplete (basis p q Q) a b O ((retainedIff p q Q O).mp H)

theorem independent {p q : Row} {R : Result p q} {a b : Value} (O : le a b)
    {X Y : Family} {m n : Nat} (M : PoleOrder R a b X m) (N : PoleOrder R a b Y n)
    (E : Agree X Y) : m=n := by
  have T := (IntrinsicRootOrder2320.nameIndependent _ O M.1.1.1 M.1.1.2.1
    N.1.1.1 N.1.1.2.1 E m).mp M.2.2.1
  exact IntrinsicRootOrder2320.unique T N.2.2.1

theorem semantic (p q : Row) (Q : Live q.num) {a b : Value} (O : le a b)
    {X : Family} (H : RootAt (retained p q Q) a b X) :
    ∃ n, PoleOrder (reduce p q Q) a b X n ∧
      (∀ m, PoleOrder (reduce p q Q) a b X m → m=n) := by
  obtain ⟨e,E,_⟩ := covers p q Q O H
  have A := (tagged e E).2
  exact ⟨weight e.1,A, fun _ B => IntrinsicRootOrder2320.unique B.2.2.1 A.2.2.1⟩

private def mapClass {s t : Row} {a b : Value}
    (f : ∀ X : Family, RootAt s a b X → RootAt t a b X) :
    Classes s a b → Classes t a b :=
  Quotient.lift (fun X : Root s a b => Quotient.mk (rootSetoid t a b) ⟨X.val,f _ X.property⟩)
    (fun _ _ h => Quotient.sound h)

private theorem mapClassInjective {s t : Row} {a b : Value}
    (f : ∀ X : Family, RootAt s a b X → RootAt t a b X)
    {X Y : Classes s a b} (E : mapClass f X = mapClass f Y) : X = Y := by
  induction X using Quotient.inductionOn with
  | _ A =>
    induction Y using Quotient.inductionOn with
    | _ B =>
      have H : Quotient.mk (rootSetoid t a b) ⟨A.val,f _ A.property⟩ =
          Quotient.mk (rootSetoid t a b) ⟨B.val,f _ B.property⟩ := E
      have J : Agree A.val B.val := Quotient.exact H
      exact Quotient.sound J

theorem asRetainedClasses (p q : Row) (Q : Live q.num) (a b : Value) (O : le a b) :
    ∃ f : Entry p q Q a b O → Classes (retained p q Q) a b,
      (∀ i j, f i=f j → i=j) ∧ (∀ x, ∃ i, f i=x) := by
  obtain ⟨g,I,S⟩ := LabeledRootCatalog2320.asClasses (basis p q Q) a b O
  let h := mapClass (fun _ H => (retainedIff p q Q O).mpr H)
  refine ⟨fun e => h (g e),fun i j E => I i j (mapClassInjective _ E),?_⟩
  intro C
  induction C using Quotient.inductionOn with
  | _ X =>
    obtain ⟨i,U⟩ := S (Quotient.mk (rootSetoid _ a b) ⟨X.val,(retainedIff p q Q O).mp X.property⟩)
    exact ⟨i,by change h (g i) = _; rw [U]; rfl⟩

theorem actual (p q : Row) (Q : Live q.num) {a b : Value} (O : CutAudit.lt a b)
    {X : Family} {n : Nat} (P : PoleOrder (reduce p q Q) a b X n) :
    RelationalTail.Supply (ReducedCompletionAgreement2330.punctured p q a b X) ∧
      ∀ M : Int, ∃ j, ∀ v, RelationalTail.Late (ReducedCompletionAgreement2330.punctured p q a b X) j v →
        ReducedPoleGrowth2330.Beyond M v :=
  ActualQuotientSingularity2330.actualPole (reduce p q Q) Q O
    (P.2.2.1.1 0 P.2.1)

#print axioms residualLive
#print axioms basis
#print axioms display
#print axioms tagged
#print axioms covers
#print axioms independent
#print axioms semantic
#print axioms asRetainedClasses
#print axioms actual
end CoefficientPole.ResidualPoleOrderCatalog2350
