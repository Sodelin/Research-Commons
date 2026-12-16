import HigherQuotientRemainder0050
import HigherStockGuard0050
import NamedIncrementTransport0045
set_option autoImplicit false
namespace CoefficientPole.ControlledQuotientJets0050
open ModulusZone (Value)
open MovingWindow (atom)
open FiniteQuotientModulus (Control horner)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E)
open MasonGuardPacket (inverseStock)
open SymbolicShift0000 (expand)
open HigherQuotientRemainder0050 (head step residual slots coefficient)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open RationalShiftFactor0000 (power)
local notation "M" => RealLinear.mul

inductive ListControl (a b : Value) : (Value → Value → List Value) → Prop where
  | nil : ListControl a b (fun _ _ => [])
  | cons {f : Value → Value → Value} {F : Value → Value → List Value} :
      Control f a b → ListControl a b F → ListControl a b (fun x y => f x y :: F x y)

variable {a b : Value} {F G : Value → Value → List Value}
private theorem fixed (c : Value) : Control (fun _ _ => c) a b := by
  have B := FiniteScalarModulus.major_bounds c
  refine ⟨⟨_,B.1,fun _ _ _ _ => B.2⟩,?_⟩
  intro j J
  have H : ¬RelationalTail.Sep j c c := fun e => noLt (refl _) (RelationalTail.pos J e)
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨H,H⟩⟩

theorem leading (C : ListControl a b F) : Control (fun x y => head (F x y)) a b := by
  cases C with
  | nil => exact fixed (atom 0)
  | cons f _ => exact f

theorem tail (C : ListControl a b F) : ListControl a b (fun x y => (F x y).tail) := by
  cases C with
  | nil => exact .nil
  | cons _ C => exact C

theorem scale {f : Value → Value → Value} (C : ListControl a b F) (B : Control f a b) :
    ListControl a b (fun x y => PolynomialIntegralScalar.coefficients (f x y) (F x y)) := by
  induction C with
  | nil => exact .nil
  | cons A _ ih => exact .cons (A.product B) ih

theorem merge (C : ListControl a b F) (B : ListControl a b G) :
    ListControl a b (fun x y => PolynomialIntegralLinearity.merge (F x y) (G x y)) := by
  induction C generalizing G with
  | nil => simpa only [PolynomialIntegralLinearity.merge] using B
  | @cons f F A C ih =>
    cases B with
    | nil => exact .cons A C
    | cons B D => exact .cons (A.sum B) (ih D)

theorem stepControl (B : ListControl a b F) (A : ListControl a b G) :
    ListControl a b (fun x y => step (F x y) (G x y)) :=
  merge (scale (tail A) (leading B)) (scale (tail B) (leading A).reflect)

theorem residualControl (B : ListControl a b F) (A : ListControl a b G) (j : Nat) :
    ListControl a b (fun x y => residual (F x y) j (G x y)) := by
  induction j generalizing G with
  | zero => exact A
  | succ j ih => exact ih (stepControl B A)

private theorem listPoly (ls : List (List Int)) :
    ListControl a b (fun x _ => ls.map (E x)) := by
  induction ls with
  | nil => exact .nil
  | cons p ps ih => exact .cons (horner (p.map atom)) ih

theorem slotControl (p : Row) (l : Nat) : ListControl a b (fun x _ => slots p l x) :=
  scale (listPoly ((expand p.num).drop l)) (fixed (inverseStock p))

def numerator (p q : Row) (l k j : Nat) (x _ : Value) : Value :=
  head (residual (slots q k x) j (slots p l x))

theorem numeratorControl (p q : Row) (l k j : Nat) : Control (numerator p q l k j) a b :=
  leading (residualControl (slotControl q k) (slotControl p l) j)

theorem denominatorHead (q : Row) (k : Nat) (x : Value) :
    Same (head (slots q k x)) (NamedLeadingBivariate0010.suffix q k x x) := by
  have Z : (SymbolicResidual0015.disp x x).v = 0 := by
    simp only [SymbolicResidual0015.disp,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg]
    rw [Int.neg_mul,Int.add_right_neg]
  have T (cs : List Value) : Same (head cs) (FiniteHornerModulus.eval (SymbolicResidual0015.disp x x) cs) := by
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp [head,FiniteHornerModulus.eval,Same,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,Z,
        Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  exact same_trans (T _) (HigherQuotientRemainder0050.evalSlots q k x x)

theorem coefficientAlias (p q : Row) (l k j : Nat) (x y : Value) :
    Same (coefficient (slots q k x) (slots p l x) j)
      (NamedBivariateGuard0030.quotient (numerator p q l k j) (HigherStockGuard0050.denominator q k 0 (j+1)) x y) := by
  apply CubicTiltFTC.prod rfl
  apply WindowPacket.inv_same
  have Pw {u v : Value} (H : Same u v) (n : Nat) : Same (power u n) (power v n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact CubicTiltFTC.prod H ih
  apply same_trans (Pw (denominatorHead q k x) (j+1))
  have eq (v : Value) (t : Nat) : power v t = SquarefreeGuardTransfer.power v t := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (M v) ih
  simp [HigherStockGuard0050.denominator, eq, SquarefreeGuardTransfer.power, Same,RealLinear.mul,atom]

theorem completed (p q : Row) (l k j : Nat) {a b : Value} {X : RelationalTail.Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : NamedContinuity.Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (SymbolicLeadingReceipt0000.stockSlot q k) a b n) :
    let C := NamedBivariatePolynomial0030.evaluate a b (fun x _ => coefficient (slots q k x) (slots p l x) j) X X
    RelationalTail.Supply C ∧ RelationalTail.Cauchy C := by
  obtain ⟨m,P,T⟩ := HigherStockGuard0050.complete q k 0 (j+1) N O H (numeratorControl p q l k j) G
  obtain ⟨S,C⟩ := T X H (NamedContinuity.close_of_agree ⟨H.2.1,H.2.1⟩ P)
  have A := NamedIncrementTransport0045.transport
    (F:=fun x _ => coefficient (slots q k x) (slots p l x) j)
    ⟨0,fun _ _ x y _ _ _ _ => coefficientAlias p q l k j x y⟩ C
  exact ⟨NamedBivariatePolynomial0030.supply O H H,(NamedGraph.trans S A ⟨A.2,A.1⟩).1⟩

#print axioms numeratorControl
#print axioms denominatorHead
#print axioms completed
end CoefficientPole.ControlledQuotientJets0050
