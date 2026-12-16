import FiniteTaylorJetFTC0230
import NormalizedResidualBound0200
set_option autoImplicit false
namespace CoefficientPole.ControlledTaylorJetFTC0230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open ControlledQuotientJets0050 (ListControl slotControl leading stepControl)
open FiniteQuotientModulus (Control)
open RationalJetPrefix0055 (jet offsetJet)
open CompletedTaylorCleared0055 (powControl)
open HigherQuotientRemainder0050 (head slots step)
open RationalShiftFactor0000 (power)
open RationalProgram (Away inv)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open WindowSlope (le)
open MovingWindow (Near)
open FreeSeam (Block)
variable {a b : Value} {A B : Value → Value → List Value}

private theorem reciprocal {F : Value → Value → Value} (C : Control F a b)
    {n : Int} (N : 0<n) (G : ∀ x y, InWindow x a b → InWindow y a b → Away n (F x y)) :
    Control (fun x y => inv (F x y)) a b := by
  refine ⟨⟨n,N,fun x y X Y => RationalProgram.inv_box N (G x y X Y)⟩,?_⟩
  intro j J
  obtain ⟨i,I,T⟩ := C.near (j*(n*n)) (Int.mul_pos J (Int.mul_pos N N))
  exact ⟨i,I,fun x y u v X Y U V XU YV =>
    RationalProgram.inv_near N (G x y X Y) (G u v U V) (T x y u v X Y U V XU YV)⟩

theorem offsetControl (CB : ListControl a b B) (CA : ListControl a b A)
    {s : Int} (S : 0<s) (G : ∀ x y, InWindow x a b → InWindow y a b → Away s (head (B x y)))
    (m i : Nat) :
    ListControl a b (fun x y => offsetJet (B x y) m (A x y) i) := by
  induction m generalizing A i with
  | zero => exact .nil
  | succ m I =>
    have P : Control (fun x y => inv (power (head (B x y)) (i+1))) a b :=
      reciprocal (powControl (ControlledQuotientJets0050.leading CB) (i+1)) (Int.pow_pos S)
        (fun x y X Y => NormalizedResidualBound0200.powerAway (head (B x y)) S (G x y X Y) (i+1))
    exact .cons ((ControlledQuotientJets0050.leading CA).product P)
      (I (stepControl CB CA) (i+1))

def rowList (p q : Row) (l k m : Nat) (x : Value) : List Value :=
  jet (slots q k x) (slots p l x) (m+1)

theorem chartList (p q : Row) (l k m : Nat) {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) :
    ListControl a b (fun x _ => rowList p q l k m x) :=
  offsetControl (slotControl q k) (slotControl p l)
    (Int.mul_pos (by decide) C.2.1) (fun x y X Y => (C.2.2.2.2.2 x y X Y).2.2.1) (m+1) 0

def rowGraph (p q : Row) (l k m : Nat) (x y v : Value) : Prop :=
  AdjacentSplice.Same (CompletedDerivativeJet0150.evaluatedDerivative p q l k m x y) v

theorem rowUniform (p q : Row) (l k m : Nat) {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (t : Int) (T : 0<t) :
    ∃ e : Int, 0<e ∧ ∀ i, e≤i → ∀ x, InWindow x a b →
      ∀ u v w, le a u → le v b → Block (rowGraph p q l k m x) a b i u v w →
        Near t w (FiniteTaylorJetFTC0230.increment (rowList p q l k m) x u v) :=
  FiniteTaylorJetFTC0230.uniform (chartList p q l k m C) t T

#print axioms offsetControl
#print axioms chartList
#print axioms rowUniform
end CoefficientPole.ControlledTaylorJetFTC0230
