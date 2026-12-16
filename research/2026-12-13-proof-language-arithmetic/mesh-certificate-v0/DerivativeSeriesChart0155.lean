import TaylorDerivativeCoefficientBound0150
import ContractedNamedChart0105
import CompletedConvergenceAlias0110
set_option autoImplicit false
namespace CoefficientPole.DerivativeSeriesChart0155
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open BernsteinLocalMargin2140 (NamedAway)
open SymbolicLeadingReceipt0000 (stockSlot)
open RationalResidualGrowth0110 (Mass)
open HigherQuotientRemainder0050 (head slots)
open SquarefreeGuardTransfer (mag)
open SymbolicResidual0015 (disp)
open SignedOrderCore (positive)

def Chart (p q : Row) (l k : Nat) (u v : Value) (X : Family) (s M N : Int) : Prop :=
  Center u v X ∧ 0<s ∧ 0≤M ∧ 0≤N ∧
  NamedAway (stockSlot q k) u v s ∧
  ∀ x y, InWindow x u v → InWindow y u v →
    Mass (slots q k x) N ∧ Mass (slots p l x) M ∧
    RationalProgram.Away (2*s) (head (slots q k x)) ∧
    4*(N*(2*s))*mag (disp x y).v≤(disp x y).d

/-- A single chart guards the constant denominator coefficient and
    provides the quarter-contraction for all rational representatives,
    with mass constants chosen before the derivative truncation order. -/
theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    (K : OrderAt q a b X k) :
    ∃ u v s M N, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      Chart p q l k u v X s M N := by
  obtain ⟨g,h,s,A,B,C,H,W,S,G,_,_⟩ :=
    SymbolicLeadingReceipt0000.model p q q k Q (SignedOrderCore.weak AB) D K
  obtain ⟨M,M0,PM⟩ := RationalResidualGrowth0110.uniform
    (ControlledQuotientJets0050.slotControl (a:=g) (b:=h) p l)
  obtain ⟨N,N0,PN⟩ := RationalResidualGrowth0110.uniform
    (ControlledQuotientJets0050.slotControl (a:=g) (b:=h) q k)
  have S2 : 0<2*s := Int.mul_pos (positive 1) S
  let r := 4*(N*(2*s))+1
  have R0 : 0≤4*(N*(2*s)) := Int.mul_nonneg (by decide) (Int.mul_nonneg N0 (Int.le_of_lt S2))
  have R : 0<r := Int.add_pos_of_nonneg_of_pos R0 (positive 0)
  obtain ⟨u,v,U,V,E,CX,T⟩ := ContractedNamedChart0105.chart q k (H AB) W S R G
  have inside (x : Value) (J : InWindow x u v) : InWindow x g h :=
    ⟨Spike.Stack.transV U J.1,Spike.Stack.transV J.2 E⟩
  refine ⟨u,v,s,M,N,Spike.Stack.transV A U,V,Spike.Stack.transV E C,CX,S,M0,N0,
    CompletedConvergenceAlias0110.retainNamedGuard G inside,fun x y WX WY => ?_⟩
  have A0 := SquarefreeGuardTransfer.same_away S2 (ControlledQuotientJets0050.denominatorHead q k x).symm
    (T x x WX WX).2
  have A1 : 4*(N*(2*s))*mag (disp x y).v≤r*mag (disp x y).v := Int.mul_le_mul_of_nonneg_right
    (Int.le_add_of_nonneg_right (show (0:Int)≤1 by decide) : 4*(N*(2*s))≤r) (Int.ofNat_zero_le _)
  exact ⟨PN x x (inside x WX) (inside x WX),PM x x (inside x WX) (inside x WX),A0,
    Int.le_trans A1 (Int.le_of_lt (T x y WX WY).1)⟩

#print axioms atRoot
end CoefficientPole.DerivativeSeriesChart0155
