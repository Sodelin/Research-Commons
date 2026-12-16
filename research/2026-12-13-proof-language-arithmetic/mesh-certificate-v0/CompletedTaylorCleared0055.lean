import ControlledQuotientJets0050
set_option autoImplicit false
namespace CoefficientPole.CompletedTaylorCleared0055
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MovingWindow (atom)
open FiniteHornerModulus (eval)
open FiniteQuotientModulus (Control)
open HigherQuotientRemainder0050 (head residual slots jetPrefix)
open ControlledQuotientJets0050 (ListControl slotControl residualControl leading stepControl)
open RationalShiftFactor0000 (power)
open SymbolicResidual0015 (disp)
open EndpointMotion (add)
open SignedOrderCore PairArithmetic
open NamedBivariatePolynomial0030 (evaluate)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center)
open NamedGraph (Agree)
local notation "M" => RealLinear.mul

variable {a b : Value}
private theorem fixed (c : Value) : Control (fun _ _ => c) a b := by
  have B := FiniteScalarModulus.major_bounds c
  refine ⟨⟨_,B.1,fun _ _ _ _ => B.2⟩,?_⟩
  intro j J
  have H : ¬RelationalTail.Sep j c c := fun e => noLt (refl _) (RelationalTail.pos J e)
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨H,H⟩⟩

private theorem fst : Control (fun x _ => x) a b := by
  obtain ⟨n,N,B⟩ := CubicTiltFTC.major a b
  exact ⟨⟨n,N,fun x _ W _ => B x W⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ H _ => H⟩⟩

theorem dispControl : Control disp a b := fst.flip.sum fst.reflect

theorem powControl {F : Value → Value → Value} (C : Control F a b) (j : Nat) :
    Control (fun x y => power (F x y) j) a b := by
  induction j with
  | zero => exact fixed (atom 1)
  | succ n ih => exact C.product ih

theorem evalControl {F : Value → Value → List Value} {h : Value → Value → Value}
    (C : ListControl a b F) (H : Control h a b) : Control (fun x y => eval (h x y) (F x y)) a b := by
  induction C with
  | nil => exact fixed (atom 0)
  | cons A _ ih => exact (H.product ih).sum A

theorem prefixControl {F G : Value → Value → List Value}
    (B : ListControl a b F) (A : ListControl a b G) (j : Nat) :
    ListControl a b (fun x y => jetPrefix (F x y) j (G x y)) := by
  induction j generalizing G with
  | zero => exact .nil
  | succ n ih => exact .cons ((powControl (ControlledQuotientJets0050.leading B) n).product (ControlledQuotientJets0050.leading A)) (ih (stepControl B A))

def scaledRaw (p q : Row) (l k j : Nat) (x y : Value) : Value :=
  M (power (head (slots q k x)) j) (eval (disp x y) (slots p l x))

def pref (p q : Row) (l k j : Nat) (x y : Value) : Value :=
  eval (disp x y) (jetPrefix (slots q k x) j (slots p l x))

def rem (p q : Row) (l k j : Nat) (x y : Value) : Value :=
  eval (disp x y) (residual (slots q k x) j (slots p l x))

def expanded (p q : Row) (l k j : Nat) (x y : Value) : Value :=
  add (M (eval (disp x y) (slots q k x)) (pref p q l k j x y))
      (M (power (disp x y) j) (rem p q l k j x y))

theorem prefControl (p q : Row) (l k j : Nat) : Control (pref p q l k j) a b :=
  evalControl (prefixControl (slotControl q k) (slotControl p l) j) dispControl

theorem remControl (p q : Row) (l k j : Nat) : Control (rem p q l k j) a b :=
  evalControl (residualControl (slotControl q k) (slotControl p l) j) dispControl

theorem scaledControl (p q : Row) (l k j : Nat) : Control (scaledRaw p q l k j) a b :=
  (powControl (ControlledQuotientJets0050.leading (slotControl q k)) j).product (evalControl (slotControl p l) dispControl)

theorem expandedControl (p q : Row) (l k j : Nat) : Control (expanded p q l k j) a b :=
  ((evalControl (slotControl q k) dispControl).product (prefControl p q l k j)).sum
    ((powControl dispControl j).product (remControl p q l k j))

/-- The arbitrary-order exact cleared Taylor identity survives completion
    at unrelated center and endpoint names, even if their raw denominator
    vanishes. Cofinality, not shared representations of the completed
    names, is used. -/
theorem completed (p q : Row) (l k j : Nat) {X Y : Family}
    (O : WindowSlope.le a b) (H : Center a b X) (K : Center a b Y) :
    Supply (evaluate a b (scaledRaw p q l k j) X Y) ∧
    Cauchy (evaluate a b (scaledRaw p q l k j) X Y) ∧
    Supply (evaluate a b (expanded p q l k j) X Y) ∧
    Cauchy (evaluate a b (expanded p q l k j) X Y) ∧
    Agree (evaluate a b (scaledRaw p q l k j) X Y) (evaluate a b (expanded p q l k j) X Y) := by
  obtain ⟨S,C⟩ := NamedBivariatePolynomial0030.completion (scaledControl p q l k j) O H K
  obtain ⟨T,D⟩ := NamedBivariatePolynomial0030.completion (expandedControl p q l k j) O H K
  exact ⟨S,C,T,D,NamedIncrementTransport0045.transport
    ⟨0,fun _ _ x y _ _ _ _ => HigherQuotientRemainder0050.cleared (slots q k x) (slots p l x) (disp x y) j⟩ D⟩

#print axioms prefControl
#print axioms remControl
#print axioms completed
end CoefficientPole.CompletedTaylorCleared0055
