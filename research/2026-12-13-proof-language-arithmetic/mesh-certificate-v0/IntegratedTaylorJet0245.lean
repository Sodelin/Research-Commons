import ControlledTaylorJetFTC0230
import PolynomialPrimitiveBuilder
set_option autoImplicit false
namespace CoefficientPole.IntegratedTaylorJet0245
open ModulusZone (Value)
open MovingWindow (atom Near)
open AdjacentSplice (Same same_trans)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply)
open NamedGraph (Agree constant)
open DerivativeSeriesChart0155 (Chart)
open ControlledQuotientJets0050 (ListControl slotControl)
open FiniteQuotientModulus (Control)
open FiniteHornerModulus (eval)
open SymbolicResidual0015 (disp)
open RationalJetPrefix0055 (jet)
open HigherQuotientRemainder0050 (slots)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open FreeSeam (Block)
open PolynomialPrimitiveBuilder (primitive divide_degree tail)
open FiniteTaylorJetFTC0230 (graph increment slope)
open SignedOrderCore (positive)
local notation "M" => RealLinear.mul
variable {a b : Value} {F : Value → Value → List Value}

private def unit (i : Nat) : Value := ⟨1,Int.ofNat (i+1),positive i⟩

private theorem divideScale (i : Nat) (c : Value) : divide_degree i c = M c (unit i) := by
  have ext {x y : Value} (n : x.v=y.v) (d : x.d=y.d) : x=y := by
    cases x; cases y; cases n; cases d; rfl
  apply ext
  · change c.v=c.v*1
    rw [Int.mul_one]
  · rfl

private theorem headFixed (c : Value) : Control (fun _ _ => c) a b :=
  ControlledQuotientJets0050.leading (.cons (by
    obtain ⟨P,E⟩ := FiniteScalarModulus.major_bounds c
    exact ⟨⟨_,P,fun _ _ _ _ => E⟩,fun j J =>
      ⟨1,by decide,fun _ _ _ _ _ _ _ _ _ _ => CanonicalSecant.same_near J rfl⟩⟩) .nil :
    ListControl a b (fun _ _ => [c]))

theorem tailControl (C : ListControl a b F) (i : Nat) :
    ListControl a b (fun x y => PolynomialPrimitiveBuilder.tail i (F x y)) := by
  induction C generalizing i with
  | nil => exact .nil
  | @cons f F P Q I =>
    change ListControl a b (fun x y => divide_degree i (f x y) :: PolynomialPrimitiveBuilder.tail (i+1) (F x y))
    simp only [divideScale]
    exact .cons (P.product (headFixed (unit i))) (I (i+1))

theorem primitiveControl (C : ListControl a b F) (c : Value) :
    ListControl a b (fun x y => primitive c (F x y)) :=
  .cons (headFixed c) (tailControl C 0)

def rowList (p q : Row) (l k m : Nat) (x : Value) : List Value :=
  primitive (atom 0) (jet (slots q k x) (slots p l x) m)

def rowGraph (p q : Row) (l k m : Nat) (x y v : Value) : Prop :=
  Same (eval (disp x y) (jet (slots q k x) (slots p l x) m)) v

/-- Differentiate the explicit antiderivative in the original coordinate:
    the shift x is fixed for the derivative and can vary between samples. -/
theorem rowDiagonal (p q : Row) (l k m : Nat) (x y : Value) :
    Same (slope (rowList p q l k m) x y y)
      (eval (disp x y) (jet (slots q k x) (slots p l x) m)) :=
  PolynomialPrimitiveBuilder.diagonal .. 

theorem rowGraphEq (p q : Row) (l k m : Nat) (x : Value) :
    graph (rowList p q l k m) x = rowGraph p q l k m x := by
  funext y v
  apply propext
  have E := PolynomialPrimitiveBuilder.recover_derivative (disp x y) (atom 0)
    (jet (slots q k x) (slots p l x) m)
  exact ⟨same_trans E.symm,same_trans E⟩

theorem rowControl (p q : Row) (l k m : Nat) {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) :
    ListControl a b (fun x _ => rowList p q l k m x) :=
  primitiveControl (ControlledTaylorJetFTC0230.offsetControl (slotControl q k) (slotControl p l)
    (Int.mul_pos (by decide) C.2.1) (fun x y X Y => (C.2.2.2.2.2 x y X Y).2.2.1) m 0) _

theorem rowExact (p q : Row) (l k m : Nat) (x y z : Value) :
    Same (area y z (slope (rowList p q l k m) x y z))
      (increment (rowList p q l k m) x y z) :=
  FiniteTaylorJetFTC0230.exact ..

theorem rowUniform (p q : Row) (l k m : Nat) {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (t : Int) (T : 0<t) :
    ∃ e : Int, 0<e ∧ ∀ i, e≤i → ∀ x, InWindow x a b →
      ∀ u v w, le a u → le v b → Block (rowGraph p q l k m x) a b i u v w →
        Near t w (increment (rowList p q l k m) x u v) := by
  obtain ⟨e,E,K⟩ := FiniteTaylorJetFTC0230.uniform (rowControl p q l k m C) t T
  refine ⟨e,E,fun i I x H u v w U V W => K i I x H u v w U V ?_⟩
  rwa [rowGraphEq p q l k m x]

theorem rowOrdinary (p q : Row) (l k m : Nat) {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (x : Value) (WX : InWindow x a b) :
    Agree (OrdinaryTag.ordinary (rowGraph p q l k m x) a b)
      (constant (increment (rowList p q l k m) x a b)) := by
  have H := FiniteTaylorJetFTC0230.ordinary (rowControl p q l k m C) x WX
  rwa [rowGraphEq p q l k m x] at H

theorem rowSupply (p q : Row) (l k m : Nat) (x : Value) (AB : CutAudit.lt a b) :
    Supply (OrdinaryTag.ordinary (rowGraph p q l k m x) a b) := by
  rw [←rowGraphEq p q l k m x]
  exact FiniteTaylorJetFTC0230.ordinarySupply _ _ AB

#print axioms rowDiagonal
#print axioms rowControl
#print axioms rowExact
#print axioms rowUniform
#print axioms rowOrdinary
#print axioms rowSupply
/-- The chosen primitive has the zero constant at the expansion center. -/
theorem rowAnchor (p q : Row) (l k m : Nat) (x : Value) :
    Same (FiniteTaylorJetFTC0230.atPoint (rowList p q l k m) x x) (atom 0) := by
  have Z : (disp x x).v=0 := by
    simp only [disp,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg]
    rw [Int.neg_mul,Int.add_right_neg]
  simp only [FiniteTaylorJetFTC0230.atPoint,rowList,primitive,eval,Same,
    EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,atom,Z,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero]

#print axioms rowAnchor
end CoefficientPole.IntegratedTaylorJet0245
