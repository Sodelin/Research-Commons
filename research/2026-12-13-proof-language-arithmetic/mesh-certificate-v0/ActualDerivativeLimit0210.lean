import DerivativeJetGeometric0210
import DerivativeChartGuards0210
import CompletedActualDerivative0200
import HornerQuotientSecant0200
set_option autoImplicit false
namespace CoefficientPole.ActualDerivativeLimit0210
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center)
open NamedGraph (Agree)
open MetricChart (Close)
open WindowOscillation (InWindow)
open MovingWindow (atom)
open NamedLeadingBivariate0010 (suffix)
open CompletedConvergenceAlias0110 (Converges)
open NamedBivariateQuotientCongr0035 (TailAway)
open NamedBivariatePolynomial0030 (evaluate)
open CompletedActualDerivative0200 (actual name)
open CompletedDerivativeJet0150 (derivativeName evaluatedDerivative)
open DerivativeSeriesChart0155 (Chart)
open RationalResidualGrowth0110 (Mass)
open HigherQuotientRemainder0050 (head slots evalSlots)
open FiniteHornerModulus (eval)
open RationalProgram (Away)
open FiniteIntervalBounds (Bounded)
open SymbolicResidual0015 (disp)
open GeometricNames0100 (Error)
open SquarefreeGuardTransfer (mag)
open SignedOrderCore (positive mulPos)

def PairGuard (q : Row) (k : Nat) (a b : Value) (s : Int) : Prop :=
  ∀ x y, InWindow x a b → InWindow y a b →
    Bounded 1 (disp x y) ∧ Away (4*s) (eval (disp x y) (slots q k x))

private theorem slotLength (p : Row) (l : Nat) (x y : Value) :
    (slots p l x).length=(slots p l y).length := by
  simp [slots,PolynomialIntegralScalar.coefficients]

/-- Engine interface records the finite list lengths in its hypotheses,
    so the error budget is uniform across rational samples of the chart. -/
def RationalEngine (dA dB : Nat) (s M N L : Int) : Prop :=
  ∀ A B : List Value, A.length=dA → B.length=dB →
    Mass A M → Mass B N → Away (2*s) (head B) →
    ∀ h, Bounded 1 h → Away (4*s) (eval h B) →
      4*(N*(2*s))*mag h.v≤h.d →
      ∀ j, Error j L (eval h (TaylorJetDerivative0150.derivativeJet B A j)) (HornerQuotientSecant0200.deriv A B h)

theorem onChart (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s M N L : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s M N) (HY : Center a b Y)
    (D : PairGuard q k a b s) (LP : 0<L)
    (E : RationalEngine (slots p l (atom 0)).length (slots q k (atom 0)).length s M N L) :
    Supply (name p q l k a b X Y) ∧ Cauchy (name p q l k a b X Y) ∧
    Converges (fun j => derivativeName p q l k j a b X Y) (name p q l k a b X Y) ∧
    Agree (CompletedSequenceLimit0155.name (DerivativeSeriesLimit0155.series p q l k a b X Y)) (name p q l k a b X Y) := by
  have C0 := C
  obtain ⟨HX,S,_,_,G,H⟩ := C0
  have K : 0<4*s := Int.mul_pos (positive 3) S
  have SA : TailAway (suffix q k) a b X Y (4*s) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,T,x,y,WX,WY,CX,CY,rfl⟩
    exact SquarefreeGuardTransfer.same_away K (evalSlots q k x y) (D x y WX WY).2
  have R : DerivativeCofinalGuard0155.LateError p q l k (actual p q l k) a b X Y L := by
    intro j
    refine ⟨0,fun _ _ x y WX WY _ _ => ?_⟩
    obtain ⟨B,A,BA,HC⟩ := H x y WX WY
    obtain ⟨HB,HBq⟩ := D x y WX WY
    unfold evaluatedDerivative
    rw [TaylorJetDerivative0150.coefficientwise]
    exact E _ _ (slotLength p l x (atom 0)) (slotLength q k x (atom 0)) A B BA _ HB HBq HC j
  obtain ⟨US,UC,V⟩ := CompletedActualDerivative0200.transport p q l k O HX HY S G K SA LP R
  have F (j : Nat) := CompletedDerivativeJet0150.complete p q l k j S O HX HY G
  exact ⟨US,UC,V,CompletedSequenceLimit0155.unique _ (fun j => (F j).1) (fun j => (F j).2)
    (DerivativeSeriesLimit0155.uniform p q l k O HY C) V⟩


theorem certified (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s M N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s M N) (HY : Center a b Y) :
    Supply (name p q l k a b X Y) ∧ Cauchy (name p q l k a b X Y) ∧
    Converges (fun j => derivativeName p q l k j a b X Y) (name p q l k a b X Y) ∧
    Agree (CompletedSequenceLimit0155.name (DerivativeSeriesLimit0155.series p q l k a b X Y)) (name p q l k a b X Y) := by
  have D : PairGuard q k a b s := by
    intro x y WX WY
    obtain ⟨U,V⟩ := DerivativeChartGuards0210.fromChart p q l k C x y WX WY
    exact ⟨U,by simpa only [←Int.mul_assoc] using V⟩
  have S2 : 0<2*s := Int.mul_pos (positive 1) C.2.1
  have S4 : 0<4*s := Int.mul_pos (positive 3) C.2.1
  let J := DerivativeJetGeometric0210.budget N M (2*s) (4*s) (slots p l (atom 0)).length (slots q k (atom 0)).length
  have JP : 0<max 1 J := Int.lt_of_lt_of_le (positive 0) (Int.le_max_left ..)
  apply onChart p q l k O C HY D JP
  intro A B AL BL AM BM BG h HB HG HC j
  have V := DerivativeJetGeometric0210.bound B A S2 S4 BG BM AM h HB HG HC j
  rw [AL,BL] at V
  exact Int.le_trans V (Int.mul_le_mul_of_nonneg_right (Int.le_max_right 1 J) (Int.le_of_lt (Int.mul_pos (Value.pos _) (Value.pos _))))

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∀ Y, Center u v Y →
        Supply (name p q l k u v X Y) ∧ Cauchy (name p q l k u v X Y) ∧
        Converges (fun j => derivativeName p q l k j u v X Y) (name p q l k u v X Y) ∧
        Agree (CompletedSequenceLimit0155.name (DerivativeSeriesLimit0155.series p q l k u v X Y)) (name p q l k u v X Y) := by
  obtain ⟨u,v,s,M,N,A,B,C,T⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB D K
  exact ⟨u,v,A,B,C,T.1,fun Y HY => certified p q l k (SignedOrderCore.weak B) T HY⟩

#print axioms onChart
#print axioms certified
#print axioms atRoot
end CoefficientPole.ActualDerivativeLimit0210
