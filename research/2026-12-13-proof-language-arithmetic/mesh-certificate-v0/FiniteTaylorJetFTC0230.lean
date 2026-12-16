import RationalDerivativeFTC0220
import TaylorJetDerivative0150
set_option autoImplicit false
namespace CoefficientPole.FiniteTaylorJetFTC0230
open ModulusZone (Value)
open MovingWindow (atom Near)
open AdjacentSplice (Same same_trans)
open SymbolicResidual0015 (disp)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open FiniteHornerDerivative (derivative diagonal)
open ControlledQuotientJets0050 (ListControl)
open NamedTernaryPolynomial0215 (Control)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open RelationalTail (Supply)
open NamedGraph (Agree constant)
open RationalJetPrefix0055 (jet)
open TaylorJetDerivative0150 (derivativeJet coefficientwise)
open SignedOrderCore (oneRep)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryAdd)
open FreeSeam (Block)
variable {a b : Value}

def atPoint (F : Value → List Value) (x y : Value) : Value :=
  eval (disp x y) (F x)

def slope (F : Value → List Value) (x y z : Value) : Value :=
  secant (disp x y) (disp x z) (F x)

def primeRead (F : Value → List Value) (x y : Value) : Value :=
  eval (disp x y) (derivative (F x))

def increment (F : Value → List Value) (x y z : Value) : Value :=
  add (atPoint F x z) (neg (atPoint F x y))

def graph (F : Value → List Value) (x y v : Value) : Prop :=
  Same (primeRead F x y) v

theorem exact (F : Value → List Value) (x y z : Value) :
    Same (area y z (slope F x y z)) (increment F x y z) :=
  same_trans (OffCenterQuotientSecant0200.translation ..) (FiniteHornerSecant.exact_change ..)

theorem slopeControl {F : Value → List Value} (C : ListControl a b (fun x _ => F x)) :
    Control (slope F) a b :=
  TernarySecantControl0215.secantControl C
    (TernarySecantControl0215.lift12 CompletedTaylorCleared0055.dispControl)
    (TernarySecantControl0215.lift13 CompletedTaylorCleared0055.dispControl)

private theorem dispSame {x y z : Value} (S : Same y z) : Same (disp x y) (disp x z) :=
  carryAdd S rfl

def packet {F : Value → List Value} (C : ListControl a b (fun x _ => F x))
    (x : Value) (WX : InWindow x a b) : WindowPacket.Packet a b where
  val := atPoint F x
  sec := slope F x
  respect := fun S => HornerRecentering1130.eval_respects (dispSame S) _
  diagonal := fun {y z} S => same_trans (diagonal (disp x y) (F x))
    (same_trans (HornerRecentering1130.eval_respects (dispSame S) _) (diagonal (disp x z) (F x)).symm)
  change := fun y z _ _ => exact F x y z
  modulus := by
    intro j J
    obtain ⟨i,I,E⟩ := (slopeControl C).near j J
    obtain ⟨m,K⟩ := oneRep I
    change i=Int.ofNat m+1 at K
    refine ⟨m,fun y z u v Y Z U V DY DZ => ?_⟩
    rw [←K] at DY DZ
    exact E x y z x u v WX Y Z WX U V (CanonicalSecant.same_near I rfl) DY DZ

theorem graphEq {F : Value → List Value} (C : ListControl a b (fun x _ => F x)) (x : Value) (WX : InWindow x a b) :
    WindowPacket.G (packet C x WX) = graph F x := by
  funext y v
  apply propext
  have E := diagonal (disp x y) (F x)
  exact ⟨same_trans E.symm,same_trans E⟩

/-- A single finite-degree mesh cutoff works for all rational expansion
    centers on the chart. No denominator of a quotient is evaluated in
    this polynomial FTC. -/
theorem uniform {F : Value → List Value} (C : ListControl a b (fun x _ => F x)) (t : Int) (T : 0<t) :
    ∃ e : Int, 0<e ∧ ∀ i, e≤i → ∀ x, InWindow x a b →
      ∀ u v w, le a u → le v b → Block (graph F x) a b i u v w →
        Near t w (increment F x u v) := by
  obtain ⟨M,MP,B⟩ := CubicTiltFTC.major a b
  let j := t*(M+M)+1
  have J : 0<j := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt T) (Int.add_nonneg (Int.le_of_lt MP) (Int.le_of_lt MP))) (by decide)
  obtain ⟨e,E,K⟩ := (slopeControl C).near j J
  refine ⟨e,E,fun i I x WX u v w AU VB W => ?_⟩
  have H : WindowPacket.Mod (packet C x WX).sec a b j e :=
    fun y z y' z' WY WZ WY' WZ' CY CZ =>
      K x y z x y' z' WX WY WZ WX WY' WZ' (CanonicalSecant.same_near E rfl) CY CZ
  rw [←graphEq C x WX] at W
  obtain ⟨g,R⟩ := W
  have UV := StepMesh.ordered g
  have A := PacketMeshExact.allowance (packet C x WX) E J H I R AU VB
  have L := PacketMeshExact.width_budget T
    (B u ⟨AU,Spike.Stack.transV UV VB⟩) (B v ⟨Spike.Stack.transV AU UV,VB⟩)
  exact ⟨GaugeLedger.small T J L A.2,GaugeLedger.small T J L A.1⟩

theorem ordinary {F : Value → List Value} (C : ListControl a b (fun x _ => F x))
    (x : Value) (WX : InWindow x a b) :
    Agree (OrdinaryTag.ordinary (graph F x) a b) (constant (increment F x a b)) := by
  have E := QuotientMeshResult.ordinary (packet C x WX)
  rwa [graphEq C x WX] at E

theorem ordinarySupply (F : Value → List Value) (x : Value) (AB : CutAudit.lt a b) :
    Supply (OrdinaryTag.ordinary (graph F x) a b) :=
  OrdinaryTag.supply.mpr ⟨AB,fun y _ _ AY YB L U => ⟨y,primeRead F x y,AY,YB,L,U,rfl⟩⟩

private theorem fixed (c : Value) : FiniteQuotientModulus.Control (fun _ _ => c) a b := by
  obtain ⟨MP,E⟩ := FiniteScalarModulus.major_bounds c
  exact ⟨⟨_,MP,fun _ _ _ _ => E⟩,
    fun j J => ⟨1,by decide,fun _ _ _ _ _ _ _ _ _ _ => CanonicalSecant.same_near J rfl⟩⟩

theorem constantList (L : List Value) : ListControl a b (fun _ _ => L) := by
  induction L with
  | nil => exact .nil
  | cons c cs I => exact .cons (fixed c) I

def jetGraph (B A : List Value) (m : Nat) (x y v : Value) : Prop :=
  Same (eval (disp x y) (derivativeJet B A m)) v

theorem jetGraphEq (B A : List Value) (m : Nat) (x : Value) :
    graph (fun _ => jet B A (m+1)) x = jetGraph B A m x := by
  funext y v
  unfold graph primeRead jetGraph
  rw [coefficientwise]

theorem jetOrdinary (B A : List Value) (m : Nat) (x : Value) (WX : InWindow x a b) :
    Agree (OrdinaryTag.ordinary (jetGraph B A m x) a b)
      (constant (increment (fun _ => jet B A (m+1)) x a b)) := by
  have H := ordinary (constantList (jet B A (m+1))) x WX
  rwa [jetGraphEq B A m x] at H

theorem jetUniform (B A : List Value) (m : Nat) (t : Int) (T : 0<t) :
    ∃ e : Int, 0<e ∧ ∀ i, e≤i → ∀ x, InWindow x a b →
      ∀ u v w, le a u → le v b → Block (jetGraph B A m x) a b i u v w →
        Near t w (increment (fun _ => jet B A (m+1)) x u v) := by
  obtain ⟨e,E,K⟩ := uniform (constantList (a:=a) (b:=b) (jet B A (m+1))) t T
  refine ⟨e,E,fun i I x X u v w U V W => K i I x X u v w U V ?_⟩
  rwa [jetGraphEq B A m x]

#print axioms exact
#print axioms uniform
#print axioms jetOrdinary
#print axioms jetUniform
end CoefficientPole.FiniteTaylorJetFTC0230
