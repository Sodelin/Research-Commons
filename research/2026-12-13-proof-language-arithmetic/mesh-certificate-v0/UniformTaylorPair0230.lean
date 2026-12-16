import UniformTaylorIncrement0230
import ActualDerivativeLimit0210
set_option autoImplicit false
namespace CoefficientPole.UniformTaylorPair0230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedContinuity (Center)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open MovingWindow (atom)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (slots)
open FiniteHornerModulus (eval)
open CompletedActualDerivative0200 (actual name)
open CompletedDerivativeJet0150 (derivativeName rational witness)
open CompletedOffCenterSecant0215 (value)
open CofinalError0105 (prefixName)
open PrimitiveIncrement (difference)
open SignedOrderCore (positive mulPos)
open GeometricNames0100 (Error)

private def budget (p q : Row) (l k : Nat) (s P N : Int) : Int :=
  DerivativeJetGeometric0210.budget N P (2*s) (2*(2*s))
    (slots p l (atom 0)).length (slots q k (atom 0)).length

private theorem slotLength (p : Row) (l : Nat) (x y : Value) :
    (slots p l x).length=(slots p l y).length := by simp [slots,PolynomialIntegralScalar.coefficients]

theorem pointError (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (m : Nat) (x y : Value)
    (WX : InWindow x a b) (WY : InWindow y a b) :
    Error m (max 1 (budget p q l k s P N)) (eval (disp x y) (rational p q l k m x))
      (actual p q l k x y) := by
  have C0 := C
  obtain ⟨_,S,_,_,_,F⟩ := C0
  have S2 := mulPos (positive 1) S
  have S4 := mulPos (positive 1) S2
  obtain ⟨B,A,BG,HC⟩ := F x y WX WY
  obtain ⟨HB,HG⟩ := DerivativeChartGuards0210.fromChart p q l k C x y WX WY
  have I := DerivativeJetGeometric0210.bound _ _ S2 S4 BG B A (disp x y) HB HG HC m
  rw [slotLength p l x (atom 0),slotLength q k x (atom 0)] at I
  exact Int.le_trans I (Int.mul_le_mul_of_nonneg_right (Int.le_max_right 1 (budget p q l k s P N))
    (Int.le_of_lt (Int.mul_pos (Value.pos _) (Value.pos _))))

/-- One derivative truncation cutoff works at all completed endpoints
    of the chart (individual later sampling cutoffs may differ). -/
theorem derivativeValues (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (j : Int) (J : 0<j) :
    ∃ d : Nat, ∀ m, d≤m → ∀ Y, Center a b Y →
      Close j (derivativeName p q l k m a b X Y) (name p q l k a b X Y) := by
  have J4 := mulPos (positive 1) (mulPos (positive 1) J)
  have L0 : 0<max 1 (budget p q l k s P N) := Int.lt_of_lt_of_le (positive 0) (Int.le_max_left ..)
  obtain ⟨d,D⟩ := GeometricNames0100.eventualScale J4 L0
  refine ⟨d,fun m M Y HY => ?_⟩
  have HC := (ActualDerivativeLimit0210.certified p q l k O C HY).2.1
  have PC := (CompletedDerivativeJet0150.complete p q l k m C.2.1 O C.1 HY C.2.2.2.2.1).2
  apply CompletedSequenceGeometric0155.closeOfCofinal PC HC J
  intro i
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O C.1 (positive i)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (positive i)
  exact ⟨_,_,CompletedDerivativeJet0150.witness p q l k m (Nat.le_refl i) ⟨WX,VX⟩ ⟨WY,VY⟩ CX CY,
    ⟨i,Nat.le_refl _,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩,
    GeometricNames0100.closePair J4 (D m M) (pointError p q l k C m x y ⟨WX,VX⟩ ⟨WY,VY⟩)⟩

/-- The value polynomial of length m+1 and its actual finite derivative
    of length m work on the same chart with one uniform order cutoff. -/
theorem paired (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (j : Int) (J : 0<j) :
    ∃ d : Nat, ∀ m, d≤m →
      (∀ U V, Center a b U → Center a b V →
        Close j (difference (prefixName p q l k a b X V (m+1)) (prefixName p q l k a b X U (m+1)))
          (difference (value p q l k a b X V) (value p q l k a b X U))) ∧
      ∀ Y, Center a b Y → Close j (derivativeName p q l k m a b X Y) (name p q l k a b X Y) := by
  obtain ⟨s,S⟩ := UniformTaylorIncrement0230.increment p q l k O C j J
  obtain ⟨t,T⟩ := derivativeValues p q l k O C j J
  exact ⟨max s t,fun m M =>
    ⟨S (m+1) (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) M) (Nat.le_succ _)),
     T m (Nat.le_trans (Nat.le_max_right ..) M)⟩⟩

#print axioms pointError
#print axioms derivativeValues
#print axioms paired
end CoefficientPole.UniformTaylorPair0230
