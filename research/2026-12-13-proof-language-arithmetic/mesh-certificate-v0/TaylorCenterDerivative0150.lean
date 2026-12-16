import CompletedDerivativeJet0150
import TaylorRemainderLimit0100
import NamedDerivativePackage0045
import FiniteHornerDerivative
set_option autoImplicit false
namespace CoefficientPole.TaylorCenterDerivative0150
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open AdjacentSplice (Same same_trans)
open FiniteHornerModulus (eval)
open MovingWindow (atom)
open RationalProgram (inv)
open HigherQuotientRemainder0050 (head step slots coefficient)
open NamedLeadingBivariate0010 (suffix)
open SymbolicQuotientIncrement0040 (cross stock)
open NamedBivariateGuard0030 (quotient)
open RelationalTail (Family)
open NamedGraph (Agree)
open NamedContinuity (Center)
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicLeadingReceipt0000 (stockSlot)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open OrientedCut (neg)
local notation "M" => RealLinear.mul

private theorem tailSlots (p : Row) (l : Nat) (x : Value) :
    (slots p l x).tail=slots p (l+1) x := by
  unfold slots PolynomialIntegralScalar.coefficients
  rw [List.drop_add_one_eq_tail_drop]
  cases (List.drop l (SymbolicShift0000.expand p.num)) <;> rfl

private theorem headMerge (A B : List Value) :
    Same (head (PolynomialIntegralLinearity.merge A B)) (add (head A) (head B)) := by
  cases A <;> cases B <;> simp [PolynomialIntegralLinearity.merge,head,add,AdjacentSplice.plus,Same,atom,Int.mul_comm]

private theorem headScale (a : Value) (A : List Value) :
    Same (head (PolynomialIntegralScalar.coefficients a A)) (M a (head A)) := by
  cases A <;> simp [PolynomialIntegralScalar.coefficients,head,Same,RealLinear.mul,atom,Int.mul_comm]

private theorem negSame {x y : Value} (H : Same x y) : Same (neg x) (neg y) := by
  unfold Same OrientedCut.neg at *
  dsimp only at *
  rw [Int.neg_mul,Int.neg_mul,H]

private theorem crossSame (p q : Row) (l k : Nat) (x : Value) :
    Same (head (step (slots q k x) (slots p l x))) (cross p q l k x x) := by
  unfold step cross
  apply same_trans (headMerge _ _)
  rw [tailSlots p l x,tailSlots q k x]
  apply carryAdd
  · apply same_trans (headScale _ _)
    exact same_trans (prod (ControlledQuotientJets0050.denominatorHead q k x)
      (ControlledQuotientJets0050.denominatorHead p (l+1) x))
      (by simp [Same,RealLinear.mul,Int.mul_comm])
  · apply same_trans (headScale _ _)
    exact same_trans (prod (negSame (ControlledQuotientJets0050.denominatorHead p l x))
      (ControlledQuotientJets0050.denominatorHead q (k+1) x))
      (by simp [Same,RealLinear.mul,neg,Int.neg_mul])

theorem rationalAlias (p q : Row) (l k : Nat) (x : Value) :
    Same (coefficient (slots q k x) (slots p l x) 1) (quotient (cross p q l k) (stock q k) x x) := by
  apply prod (crossSame p q l k x)
  apply WindowPacket.inv_same
  let h := head (slots q k x)
  have P : Same (RationalShiftFactor0000.power h 2) (M h h) := by
    simp [RationalShiftFactor0000.power,Same,RealLinear.mul,atom,Int.mul_assoc]
  exact same_trans P (prod (ControlledQuotientJets0050.denominatorHead q k x)
    (ControlledQuotientJets0050.denominatorHead q k x))

/-- The first nonconstant Taylor coefficient equals the separately
    certified completed derivative, not just its rational proxy. -/
theorem completedAlias (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Agree (TaylorRemainderLimit0100.coefficientName p q l k 1 a b X)
      (NamedRegularizedDerivative0045.divided p q l k a b X X) := by
  obtain ⟨A,AC⟩ := ControlledQuotientJets0050.completed p q l k 1 N O H G
  obtain ⟨B,BC⟩ := NamedNextCoefficient0040.completedNext p q l k O H N G
  apply (RelationalTail.same_iff A B AC BC).mpr
  apply JoinAudit.exact_enough A B AC BC
  intro i
  obtain ⟨x,L,U,C⟩ := NamedContinuity.approximate O H (SignedOrderCore.positive i)
  exact ⟨_,_,⟨i,Nat.le_refl _,x,x,⟨L,U⟩,⟨L,U⟩,C,C,rfl⟩,
    ⟨i,Nat.le_refl _,x,x,⟨L,U⟩,⟨L,U⟩,C,C,rfl⟩,rationalAlias p q l k x⟩

theorem finiteAtZero (p q : Row) (l k j : Nat) (x : Value) :
    Same (eval (SymbolicResidual0015.disp x x) (CompletedDerivativeJet0150.rational p q l k (j+1) x))
      (coefficient (slots q k x) (slots p l x) 1) := by
  have Z : (SymbolicResidual0015.disp x x).v=0 := by
    simp only [SymbolicResidual0015.disp,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg]
    rw [Int.neg_mul,Int.add_right_neg]
  unfold CompletedDerivativeJet0150.rational
  rw [List.range_succ_eq_map]
  simp [eval,CompletedDerivativeJet0150.sample,CompletedDerivativeJet0150.scale,FiniteHornerDerivative.scale,Same,RealLinear.mul,
    EndpointMotion.add,AdjacentSplice.plus,Z,atom,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

/-- Every truncation with a linear term has exactly the actual
    derivative's completed center value after differentiation. -/
theorem finiteCenter (p q : Row) (l k j : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Agree (CompletedDerivativeJet0150.derivativeName p q l k (j+1) a b X X)
      (NamedRegularizedDerivative0045.divided p q l k a b X X) := by
  obtain ⟨A,AC⟩ := CompletedDerivativeJet0150.complete p q l k (j+1) N O H H G
  obtain ⟨B,BC⟩ := ControlledQuotientJets0050.completed p q l k 1 N O H G
  have E : Agree (CompletedDerivativeJet0150.derivativeName p q l k (j+1) a b X X)
      (TaylorRemainderLimit0100.coefficientName p q l k 1 a b X) := by
    apply (RelationalTail.same_iff A B AC BC).mpr
    apply JoinAudit.exact_enough A B AC BC
    intro i
    obtain ⟨x,L,U,C⟩ := NamedContinuity.approximate O H (SignedOrderCore.positive i)
    exact ⟨_,_,CompletedDerivativeJet0150.witness p q l k (j+1) (Nat.le_refl i) ⟨L,U⟩ ⟨L,U⟩ C C,
      ⟨i,Nat.le_refl _,x,x,⟨L,U⟩,⟨L,U⟩,C,C,rfl⟩,finiteAtZero p q l k j x⟩
  exact NamedGraph.trans B E (completedAlias p q l k N O H G)

#print axioms finiteAtZero
#print axioms finiteCenter
#print axioms rationalAlias
#print axioms completedAlias
end CoefficientPole.TaylorCenterDerivative0150
