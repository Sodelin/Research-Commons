import RationalReduction2325
import ExactQuotientAdmission2325
set_option autoImplicit false
namespace CoefficientPole.ReducedQuotientFTC2325
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open WindowSlope (le)
open RationalReduction2325 (reduce residualDen residualNum)
open ExactQuotientAdmission2325 (Outcome EndpointLaw)
open PolynomialDecisionNamed2200 (NamedRoot)
open NamedRootUniquenessInterface2225 (RootAt)

abbrev Admission {p q : Row} (r : RationalReduction2325.Result p q) (a b : Value) :=
  Outcome (residualDen r) a b

def run (p q : Row) (Q : IntegerPseudoEuclid.Live q.num) (a b : Value) (O : le a b) :
    Admission (reduce p q Q) a b :=
  ExactQuotientAdmission2325.run (residualDen (reduce p q Q)) a b O

theorem consequences {p q : Row} (r : RationalReduction2325.Result p q)
    (a b : Value) (O : le a b) :
    match ExactQuotientAdmission2325.run (residualDen r) a b O with
    | .admit _ _ _ =>
        RawPointFTC.Ordinary (residualDen r) a b (coefficients (residualNum r)) ∧
        ExecutableRawFTC2200.Completed (residualDen r) a b (coefficients (residualNum r)) ∧
        (CutAudit.lt a b →
          RationalProgram.Result (QuotientPacket.slope (coefficients (residualNum r))
            (coefficients (residualDen r))) a b ∧
          EndpointLaw (residualDen r) a b (coefficients (residualNum r)))
    | .reject _ => ∃ X, RootAt (residualDen r) a b X ∧ RootAt q a b X ∧ ¬RootAt (residualNum r) a b X := by
  cases ExactQuotientAdmission2325.run (residualDen r) a b O with
  | admit k T H => exact ExactQuotientAdmission2325.transfers H O (coefficients (residualNum r))
  | reject R =>
    obtain ⟨X,C,Z⟩ := R
    exact ⟨X,⟨C,Z⟩,RationalReduction2325.retained r O ⟨C,Z⟩⟩

theorem exact (p q : Row) (Q : IntegerPseudoEuclid.Live q.num) (a b : Value) (O : le a b) :
    (run p q Q a b O).admitted=true ↔ ¬ NamedRoot (residualDen (reduce p q Q)) a b :=
  ExactQuotientAdmission2325.exactAdmission _ a b O

inductive Total (p q : Row) (a b : Value) where
  | zeroDenominator (zero : ∀ x, (MasonGuardRational.read q x).v=0)
  | processed (live : IntegerPseudoEuclid.Live q.num)
      (result : Admission (reduce p q live) a b)

/-- Also distinguishes the identically zero denominator, with no supplied liveness. -/
def total (p q : Row) (a b : Value) (O : le a b) : Total p q a b :=
  match MasonBasisCoverage.classify q.num with
  | .identicallyZero _ E => .zeroDenominator (MasonBasisCoverage.allZeroReads q E)
  | .nonzero i D _ _ =>
    let L : IntegerPseudoEuclid.Live q.num := ⟨i,((ListDegree.last_exact _ _).mp D).2⟩
    .processed L (run p q L a b O)

#print axioms total
#print axioms run
#print axioms consequences
#print axioms exact
end CoefficientPole.ReducedQuotientFTC2325
