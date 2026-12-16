import CompletedOffCenterSecant0215
import CompletedSequenceGeometric0155
import GeometricErrorCongruence0210
import RationalGeometricError0110
set_option autoImplicit false
namespace CoefficientPole.UniformTaylorIncrement0230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late lower_cutoff)
open NamedContinuity (Center)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open CofinalError0105 (prefixName)
open CompletedOffCenterSecant0215 (value)
open PrimitiveIncrement (difference)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (slots evalSlots)
open RationalJetPrefix0055 (jet)
open FiniteHornerModulus (eval)
open SquarefreeGuardTransfer (mag)
open SignedOrderCore (positive mulPos)
open EndpointMotion (add)
open OrientedCut (neg)
open GeometricNames0100 (Error)
open SymbolicLeadingReceipt0000 (stockSlot)

theorem differenceClose {F G U V : Family} {j : Int} (A : Close (2*j) F G) (B : Close (2*j) U V) :
    Close j (difference F U) (difference G V) := by
  obtain ⟨i,I⟩ := A
  obtain ⟨l,L⟩ := B
  refine ⟨max i l,fun _ _ W Z => ?_⟩
  obtain ⟨x,u,X,U0,rfl⟩ := PrimitiveIncrement.late.mp W
  obtain ⟨y,v,Y,V0,rfl⟩ := PrimitiveIncrement.late.mp Z
  have H := I x y (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) Y)
  have T := L u v (lower_cutoff (Nat.le_max_right ..) U0) (lower_cutoff (Nat.le_max_right ..) V0)
  exact ⟨CircleCompletion.joinNear H.1 (fun E => T.2 (OrientedCut.reflected.mp E)),
    CircleCompletion.joinNear H.2 (fun E => T.1 (OrientedCut.reflected.mp E))⟩

private theorem pairError (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (m : Nat) (x y : Value)
    (WX : InWindow x a b) (WY : InWindow y a b) :
    Error m (P*(2*(2*s))+1) (eval (disp x y) (jet (slots q k x) (slots p l x) m))
      (quotient (suffix p l) (suffix q k) x y) := by
  have C0 := C
  obtain ⟨_,S,_,NP,_,F⟩ := C0
  have S2 : 0<2*s := Int.mul_pos (positive 1) S
  have S4 := Int.mul_pos (positive 1) S2
  have ⟨BB,BA,BG,HC⟩ := F x y WX WY
  have ⟨H,HG⟩ := DerivativeChartGuards0210.fromChart p q l k C x y WX WY
  have NN := Int.mul_nonneg NP (Int.le_of_lt S2)
  have L : 2*((2*s)*N) ≤ 4*(N*(2*s)) := by rw [Int.mul_comm (2*s) N]; omega
  have Q := Int.le_trans (Int.mul_le_mul_of_nonneg_right L (Int.ofNat_zero_le
    (disp x y).v.natAbs)) HC
  have E := RationalGeometricError0110.bound _ _ (disp x y) (2*s) (2*(2*s)) N P S2 S4 BB BA BG HG H Q m
  exact GeometricErrorCongruence0210.replaceTarget E
    (CubicTiltFTC.prod (evalSlots p l x y) (WindowPacket.inv_same (evalSlots q k x y))) (by omega)

/-- The choice of truncation order is uniform over all completed endpoints
    in the quarter-contracted derivative chart. The individual readout
    cutoff inside Close is allowed to depend on the endpoint. -/
theorem values (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (j : Int) (J : 0<j) :
    ∃ d : Nat, ∀ m, d≤m → ∀ Y, Center a b Y →
      Close j (prefixName p q l k a b X Y m) (value p q l k a b X Y) := by
  have C0 := C
  obtain ⟨HX,S,PP,_,G,_⟩ := C0
  have S4 := mulPos (positive 1) (mulPos (positive 1) S)
  have LP : 0<P*(2*(2*s))+1 := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg PP (Int.le_of_lt S4)) (positive 0)
  have J4 := mulPos (positive 1) (mulPos (positive 1) J)
  obtain ⟨d,D⟩ := GeometricNames0100.eventualScale J4 LP
  refine ⟨d,fun m M Y HY => ?_⟩
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O HX HY
  obtain ⟨PS,PC⟩ := CompletedHornerArithmetic0055.completed DS DC _
    (CompletedJetWitness0055.available p q l k m S O HX G)
  have VC := (CompletedOffCenterSecant0215.completeValue p q l k O C HY).2
  apply CompletedSequenceGeometric0155.closeOfCofinal PC VC J
  intro i
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O HX (positive i)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (positive i)
  have L := CompletedHornerArithmetic0055.witness
    (H:=evaluate a b disp X Y) ⟨i,Nat.le_refl _,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩ _ _
    (CompletedJetWitness0055.witness p q l k m (Nat.le_refl _) ⟨WX,VX⟩ CX)
  exact ⟨_,_,L,⟨i,Nat.le_refl _,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩,
    GeometricNames0100.closePair J4 (D m M) (pairError p q l k C m x y ⟨WX,VX⟩ ⟨WY,VY⟩)⟩

theorem increment (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (j : Int) (J : 0<j) :
    ∃ d : Nat, ∀ m, d≤m → ∀ U V, Center a b U → Center a b V →
      Close j (difference (prefixName p q l k a b X V m) (prefixName p q l k a b X U m))
        (difference (value p q l k a b X V) (value p q l k a b X U)) := by
  obtain ⟨d,D⟩ := values p q l k O C (2*j) (mulPos (positive 1) J)
  exact ⟨d,fun m M U V HU HV => differenceClose (D m M V HV) (D m M U HU)⟩

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (R : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ a' b', WindowSlope.le a a' ∧ CutAudit.lt a' b' ∧ WindowSlope.le b' b ∧ Center a' b' X ∧
      ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m → ∀ U V, Center a' b' U → Center a' b' V →
        Close j (difference (prefixName p q l k a' b' X V m) (prefixName p q l k a' b' X U m))
          (difference (value p q l k a' b' X V) (value p q l k a' b' X U)) := by
  obtain ⟨u,v,s,P,N,A,B,C,D⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB R K
  exact ⟨u,v,A,B,C,D.1,increment p q l k (SignedOrderCore.weak B) D⟩

#print axioms differenceClose
#print axioms values
#print axioms increment
#print axioms atRoot
end CoefficientPole.UniformTaylorIncrement0230
