import SingularityPanelAdapter2345
import SingularitySupportCatalog2345
import PanelStockInvariant2345
set_option autoImplicit false
namespace CoefficientPole.ComputedSingularityCatalog2345
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RationalReduction2325 (reduce residualDen)
open SingularitySupportCatalog2345 (retainedRow holeRow retained_live hole_live retained_iff hole_iff)
open SingularityPanelAdapter2345 (Partition Catalog build counts)
open WindowSlope (le)
open IntegerPseudoEuclid (Live)

def partition (p q : Row) (Q : Live q.num) (a b : Value) (O : le a b) :
    Partition (reduce p q Q) a b := by
  let R := reduce p q Q
  let t := residualDen R
  refine ⟨retainedRow q Q t,holeRow q Q t,retained_live q Q t,hole_live q Q t,?_,?_,?_,?_⟩
  · intro X
    exact (retained_iff q Q t O).trans ⟨fun H => H.2,
      fun D => ⟨(RationalReduction2325.retained R O D).1,D⟩⟩
  · intro X
    exact (hole_iff q Q t O).trans ⟨fun H => RationalReduction2325.removable R H.1 H.2,
      fun H => ⟨H.2.2.1,H.2.2.2⟩⟩
  · intro X
    constructor
    · intro D
      rcases OriginalRootReduction2340.classifyAtOriginal
        (OriginalRootReduction2340.basisFromLive q Q) t O D with A|A
      · exact Or.inl ((retained_iff q Q t O).mpr ⟨D,A⟩)
      · exact Or.inr ((hole_iff q Q t O).mpr ⟨D,A⟩)
    · intro D
      exact D.elim (fun A => ((retained_iff q Q t O).mp A).1)
        (fun A => ((hole_iff q Q t O).mp A).1)
  · intro X D H
    exact RationalReduction2325.rootNotApart O ((retained_iff q Q t O).mp D).2
      ((hole_iff q Q t O).mp H).2

def run (p q : Row) (Q : Live q.num) (a b : Value) (O : le a b) :
    Catalog (partition p q Q a b O) :=
  build (partition p q Q a b O) O

inductive Total (p q : Row) (a b : Value) (O : le a b) where
  | undefined (zero : ∀ x, (MasonGuardRational.read q x).v=0)
  | classified (Q : Live q.num) (C : Catalog (partition p q Q a b O))

def total (p q : Row) (a b : Value) (O : le a b) : Total p q a b O :=
  match MasonBasisCoverage.classify q.num with
  | .identicallyZero _ E => .undefined (MasonBasisCoverage.allZeroReads q E)
  | .nonzero i H _ _ =>
    let Q : Live q.num := ⟨i,((ListDegree.last_exact _ _).mp H).2⟩
    .classified Q (run p q Q a b O)

def inventory {p q : Row} {a b : Value} {O : le a b} :
    Total p q a b O → Option (Nat × Nat)
  | .undefined _ => none
  | .classified _ C => some (counts C)

/-- Any complete original panel counts exactly the sum of the two
    computed classes, independent of where its subdivisions were made. -/
theorem additiveCount (p q : Row) (Q : Live q.num) (a b : Value) (O : le a b)
    (T : NamedRootPanel2235.Panel q a b) :
    let C := run p q Q a b O
    NamedRootPanel2235.stock T = (counts C).1 + (counts C).2 := by
  let P := partition p q Q a b O
  let C := run p q Q a b O
  exact PanelStockInvariant2345.partitionStock T C.poles C.holes
    (fun X R => (P.exhaustive X).mpr (.inl R))
    (fun X R => (P.exhaustive X).mpr (.inr R))
    (fun X Y A B E => P.disjoint Y
      (RootNameCongruence2320.transport P.poles a b O B.1.1 B.1.2.1 E A) B)
    (fun X D => (P.exhaustive X).mp D)

#print axioms additiveCount
#print axioms partition
#print axioms run
#print axioms total
end CoefficientPole.ComputedSingularityCatalog2345
