import HigherPoleAudit2330
import IntrinsicRootOrder2320
import KnownDenominatorSingularity2340
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace CoefficientPole.ReductionOrderFixture2350
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open ModulusZone (Value)
open MovingWindow (atom)
open NamedGraph (constant)
open NamedRootUniquenessInterface2225 (RootAt)
open PoleFixture (In)
open NamedDerivativeOrder2320 (derivativeRow)
open IntrinsicRootOrder2320 (OrderAt)
open RationalReduction2325 (residualDen)
open HigherPoleAudit2330 (partly deleted cube)

theorem exactRootAtRational (p : Row) (a b t : Value) (I : In a b t) :
    RootAt p a b (constant t) ↔ (read p t).v=0 := by
  constructor
  · intro A
    exact QuadraticIrrationalAudit2230.rational_read_of_root p a b t _ I
      ⟨A.1.2.1,A.1.2.1⟩ A.2
  · intro H
    exact ⟨BernsteinLocalMargin2140.rationalCenter I,
      BernsteinConstantZero2200.rational_named_zero p a b t I H⟩

theorem rationalIntrinsicOrder (p : Row) (a b t : Value) (I : In a b t) (n : Nat) :
    OrderAt p a b (constant t) n ↔
      (∀ j, j<n → (read (derivativeRow p j) t).v=0) ∧ (read (derivativeRow p n) t).v≠0 := by
  constructor
  · intro H
    exact ⟨fun j J => (exactRootAtRational _ a b t I).mp (H.1 j J),
      fun E => H.2 ((exactRootAtRational _ a b t I).mpr E)⟩
  · intro H
    exact ⟨fun j J => (exactRootAtRational _ a b t I).mpr (H.1 j J),
      fun E => H.2 ((exactRootAtRational _ a b t I).mp E)⟩

def a := atom 0
def b := atom 2
def t := atom 1
def I : In a b t := ⟨by decide,by decide⟩
def residual := residualDen partly
def reducedHole := residualDen deleted
def reads (p : Row) (n : Nat) := (List.range (n+1)).map fun j => ((read (derivativeRow p j) t).v,(read (derivativeRow p j) t).d)

theorem exactReadouts :
    reads residual 2=[(0,1),(0,1),(2,1)] ∧
    reads reducedHole 0=[(1,1)] ∧
    reads partly.common 1=[(0,1),(1,1)] ∧
    reads cube 3=[(0,1),(0,1),(0,1),(6,1)] := by decide

theorem residualOrder : OrderAt residual a b (constant t) 2 := by
  apply (rationalIntrinsicOrder residual a b t I 2).mpr
  refine ⟨?_,by decide⟩
  intro j J
  by_cases E : j=0
  · subst j
    decide
  · have F : j=1 := by omega
    subst j
    decide

theorem completeHoleOrder : OrderAt reducedHole a b (constant t) 0 := by
  exact (rationalIntrinsicOrder reducedHole a b t I 0).mpr ⟨fun _ H => False.elim (Nat.not_lt_zero _ H),by decide⟩

theorem originalOrderThree : OrderAt cube a b (constant t) 3 := by
  apply (rationalIntrinsicOrder cube a b t I 3).mpr
  refine ⟨?_,by decide⟩
  intro j J
  by_cases E : j=0
  · subst j
    decide
  by_cases L : j=1
  · subst j
    decide
  have F : j=2 := by omega
  subst j
  decide

theorem commonOrderOne : OrderAt partly.common a b (constant t) 1 := by
  apply (rationalIntrinsicOrder partly.common a b t I 1).mpr
  refine ⟨?_,by decide⟩
  intro j J
  have E : j=0 := by omega
  subst j
  decide

def liveResidual : IntegerPseudoEuclid.Live residual.num := ⟨2,by decide⟩
def basis := OriginalRootReduction2340.basisFromLive residual liveResidual

theorem residualLabel : NamedRootLabels2315.HasLabel basis a b (constant t) 2 := by
  have H := (exactRootAtRational residual a b t I).mpr (by decide)
  exact (IntrinsicRootOrder2320.labelIffOrder basis (by decide) H 2).mpr residualOrder

theorem residualLabelUnique (n : Nat) :
    NamedRootLabels2315.HasLabel basis a b (constant t) n → n=2 :=
  fun H => IntrinsicRootOrder2320.basisIndependent basis basis (by decide) H residualLabel

#print axioms rationalIntrinsicOrder
#print axioms exactReadouts
#print axioms residualOrder
#print axioms completeHoleOrder
#print axioms originalOrderThree
#print axioms commonOrderOne
#print axioms residualLabelUnique
end CoefficientPole.ReductionOrderFixture2350
