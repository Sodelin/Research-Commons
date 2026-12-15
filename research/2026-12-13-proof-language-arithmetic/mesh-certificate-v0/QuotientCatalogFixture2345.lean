import LocalHoleNotGlobal2335
import PairedBernsteinSearch2305
import KnownDenominatorSingularity2340
import SingularitySupportCatalog2345
import SingularityPanelAdapter2345
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace CoefficientPole.QuotientCatalogFixture2345
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open RationalReduction2325 (residualDen)
open LocalHoleNotGlobal2335 (p q R)
open NamedRootPanel2235 (stock)
open WindowSlope (le)

def count (r : Row) (a b : Value) (O : le a b) (d : Nat := 4) :=
  (PairedBernsteinSearch2305.nonzero r d a b O).map stock

def pairedCounts (a b : Value) (O : le a b) :=
  (count q a b O,count (residualDen R) a b O)

#eval pairedCounts (atom 0) (atom 3) (by decide)
#eval pairedCounts (atom 0) (atom 1) (by decide)
#eval pairedCounts (atom 1) (atom 1) (by decide)
#eval pairedCounts (atom 1) (atom 2) (by decide)
#eval pairedCounts (atom 2) (atom 2) (by decide)
#eval pairedCounts (atom 2) (atom 3) (by decide)

theorem exactPairs :
    pairedCounts (atom 0) (atom 3) (by decide)=(some 2,some 1) ∧
    pairedCounts (atom 0) (atom 1) (by decide)=(some 1,some 0) ∧
    pairedCounts (atom 1) (atom 1) (by decide)=(none,none) ∧
    pairedCounts (atom 1) (atom 2) (by decide)=(some 2,some 1) ∧
    pairedCounts (atom 2) (atom 2) (by decide)=(none,none) ∧
    pairedCounts (atom 2) (atom 3) (by decide)=(some 1,some 1) := by decide

theorem closedCensuses :
    Nonempty (FiniteRootCardinality2235.Panel q (atom 1) (atom 2) 2) ∧
    Nonempty (FiniteRootCardinality2235.Panel (residualDen R) (atom 1) (atom 2) 1) :=
  ⟨PairedBernsteinSearch2305.supportedSound _ 4 _ _ (by decide) _ (by decide),
   PairedBernsteinSearch2305.supportedSound _ 4 _ _ (by decide) _ (by decide)⟩


open AdjacentSplice (Same)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedGraph (constant)
open MasonGuardRational (read)

def atPoint (s : Row) (a b : Value) (O : le a b) (E : Same a b) :
    NamedRootPanel2235.Panel s a b :=
  if Z : (read s a).v=0 then
    .isolated O ⟨constant a,⟨BernsteinLocalMargin2140.rationalCenter ⟨Int.le_refl _,O⟩,
      BernsteinConstantZero2200.rational_named_zero s a b a ⟨Int.le_refl _,O⟩ Z⟩,
      fun _ H => ConstantRootPanel2240.pointName O E H.1⟩
  else .empty O (fun ⟨X,C,A⟩ =>
    Z (QuadraticIrrationalAudit2230.rational_read_of_root s a b a X ⟨Int.le_refl _,O⟩
      (let H := ConstantRootPanel2240.pointName O E C; ⟨H.2,H.1⟩) A))

theorem singletonCounts :
    stock (atPoint q (atom 1) (atom 1) (by decide) rfl)=1 ∧
    stock (atPoint (residualDen R) (atom 1) (atom 1) (by decide) rfl)=0 ∧
    stock (atPoint q (atom 2) (atom 2) (by decide) rfl)=1 ∧
    stock (atPoint (residualDen R) (atom 2) (atom 2) (by decide) rfl)=1 := by decide


open LocalHoleNotGlobal2335 (Q)
open SingularitySupportCatalog2345 (retainedRow holeRow retained_iff hole_iff retained_live hole_live)

def partition (a b : Value) (O : le a b) : SingularityPanelAdapter2345.Partition R a b where
  poles := retainedRow q Q (residualDen R)
  holes := holeRow q Q (residualDen R)
  polesLive := retained_live q Q (residualDen R)
  holesLive := hole_live q Q (residualDen R)
  poleExact X := (retained_iff q Q (residualDen R) O).trans
    ⟨fun H => H.2,fun H => ⟨(RationalReduction2325.retained R O H).1,H⟩⟩
  holeExact X := (hole_iff q Q (residualDen R) O).trans
    ⟨fun H => RationalReduction2325.removable R H.1 H.2,fun H => ⟨H.2.2.1,H.2.2.2⟩⟩
  exhaustive X := ⟨SingularitySupportCatalog2345.exhaustive q Q (residualDen R) O,
    fun H => H.elim (fun I => ((retained_iff q Q (residualDen R) O).mp I).1)
      (fun I => ((hole_iff q Q (residualDen R) O).mp I).1)⟩
  disjoint X := SingularitySupportCatalog2345.disjoint q Q (residualDen R) O

def explicitSingleton (x : Value) : SingularityPanelAdapter2345.Catalog (partition x x (Int.le_refl _)) :=
  ⟨atPoint (retainedRow q Q (residualDen R)) x x (Int.le_refl _) rfl,
   atPoint (holeRow q Q (residualDen R)) x x (Int.le_refl _) rfl⟩

theorem actualSplitCounts :
    SingularityPanelAdapter2345.counts (explicitSingleton (atom 1))=(0,1) ∧
    SingularityPanelAdapter2345.counts (explicitSingleton (atom 2))=(1,0) ∧
    count (retainedRow q Q (residualDen R)) (atom 0) (atom 3) (by decide)=some 1 ∧
    count (holeRow q Q (residualDen R)) (atom 0) (atom 3) (by decide)=some 1 ∧
    count (retainedRow q Q (residualDen R)) (atom 0) (atom 1) (by decide)=some 0 ∧
    count (holeRow q Q (residualDen R)) (atom 0) (atom 1) (by decide)=some 1 ∧
    count (retainedRow q Q (residualDen R)) (atom 2) (atom 3) (by decide)=some 1 ∧
    count (holeRow q Q (residualDen R)) (atom 2) (atom 3) (by decide)=some 0 := by decide

#print axioms exactPairs
#print axioms closedCensuses
#print axioms singletonCounts
#print axioms actualSplitCounts
end CoefficientPole.QuotientCatalogFixture2345
