import DerivativeSeriesChart0155
import DerivativeCofinalGuard0155
import CompletedDerivativeJet0150
import CompletedSequenceLimit0155
import TaylorCenterDerivative0150
set_option autoImplicit false
namespace CoefficientPole.DerivativeSeriesLimit0155
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open MetricChart (Close)
open CompletedConvergenceAlias0110 (Converges)
open CompletedDerivativeJet0150 (derivativeName witness rational)
open CompletedSequenceLimit0155 (UniformCauchy name)
open DerivativeSeriesChart0155 (Chart)
open WindowOscillation (InWindow)
open IntrinsicRootOrder2320 (OrderAt)
open NamedRootUniquenessInterface2225 (RootAt)
open MovingWindow (Near)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (slots)
open SignedOrderCore (positive)

abbrev series (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) : Nat → Family :=
  fun m => derivativeName p q l k m a b X Y

theorem uniform (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s M N : Int}
    (O : WindowSlope.le a b) (HY : Center a b Y) (C : Chart p q l k a b X s M N) :
    UniformCauchy (series p q l k a b X Y) :=
  DerivativeCofinalGuard0155.fromChart p q l k O C HY

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      (∀ Y, Center u v Y →
        Supply (name (series p q l k u v X Y)) ∧ Cauchy (name (series p q l k u v X Y)) ∧
        Converges (series p q l k u v X Y) (name (series p q l k u v X Y))) ∧
      Agree (name (series p q l k u v X X)) (NamedRegularizedDerivative0045.divided p q l k u v X X) := by
  obtain ⟨u,v,s,M,N,A,B,C,F⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB D K
  have F0 := F
  obtain ⟨HX,S,_,_,G,_⟩ := F0
  have O := SignedOrderCore.weak B
  have all (Y : Family) (HY : Center u v Y) (m : Nat) :=
    CompletedDerivativeJet0150.complete p q l k m S O HX HY G
  refine ⟨u,v,A,B,C,HX,fun Y HY => CompletedSequenceLimit0155.complete _ (fun m => (all Y HY m).1)
    (fun m => (all Y HY m).2) (uniform p q l k O HY F),?_⟩
  apply CompletedSequenceLimit0155.unique _ (fun m => (all X HX m).1)
    (fun m => (all X HX m).2) (uniform p q l k O HX F)
  intro e EP
  refine ⟨1,fun m M => ?_⟩
  cases m with
  | zero => exact (Nat.not_succ_le_zero 0 M).elim
  | succ n => exact NamedContinuity.close_of_agree (TaylorCenterDerivative0150.finiteCenter p q l k n S O HX G) EP

#print axioms uniform
#print axioms atRoot
end CoefficientPole.DerivativeSeriesLimit0155
