import TaylorJetDerivative0150
import CofinalError0105
import CompletedJetWitness0055
import CompletedTaylorCleared0055
set_option autoImplicit false
namespace CoefficientPole.CompletedDerivativeJet0150
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late)
open NamedGraph (constant Agree)
open NamedContinuity (Center)
open MetricChart (Close)
open MovingWindow (atom)
open WindowOscillation (InWindow)
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (coefficient slots)
open CompletedHornerArithmetic0055 (horner LateList)
open AdjacentSplice (Same)
local notation "M" => RealLinear.mul

def scale (j : Nat) (v : Value) : Value := FiniteHornerDerivative.scale (j+1) v

def sample (p q : Row) (l k j : Nat) (x : Value) : Value :=
  scale j (coefficient (slots q k x) (slots p l x) (j+1))

def entry (p q : Row) (l k j : Nat) (a b : Value) (X : Family) : Family :=
  evaluate a b (fun x _ => sample p q l k j x) X X

def names (p q : Row) (l k j : Nat) (a b : Value) (X : Family) : List Family :=
  (List.range j).map (fun i => entry p q l k i a b X)

def rational (p q : Row) (l k j : Nat) (x : Value) : List Value :=
  (List.range j).map (fun i => sample p q l k i x)

def derivativeName (p q : Row) (l k j : Nat) (a b : Value) (X Y : Family) : Family :=
  horner (evaluate a b disp X Y) (names p q l k j a b X)

theorem completeEntry (p q : Row) (l k j : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Supply (entry p q l k j a b X) ∧ Cauchy (entry p q l k j a b X) := by
  let U := evaluate a b (fun x _ => coefficient (slots q k x) (slots p l x) (j+1)) X X
  let v := atom (Int.ofNat j+1)
  let V := constant v
  have HV := BernsteinLocalMargin2140.rationalCenter (a:=v) (b:=v) (x:=v)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  obtain ⟨US,UC⟩ := ControlledQuotientJets0050.completed p q l k (j+1) N O H G
  have PC := CompletedHornerArithmetic0055.productCauchy US HV.1 UC HV.2.1
  have ES : Supply (entry p q l k j a b X) := NamedBivariatePolynomial0030.supply O H H
  have EC : Cauchy (entry p q l k j a b X) := by
    intro i I
    obtain ⟨d,D⟩ := PC i I
    refine ⟨d,?_⟩
    intro x y WX WY
    have pack (z : Value) (W : Late (entry p q l k j a b X) d z) : Late (RealLinear.product U V) d z := by
      obtain ⟨t,T,u,w,WU,WW,CU,CW,rfl⟩ := W
      have L : Late U d (coefficient (slots q k u) (slots p l u) (j+1)) :=
        ⟨t,T,u,w,WU,WW,CU,CW,rfl⟩
      exact (RealLinear.center U V).pack _ _ _ L ⟨d,Nat.le_refl _,rfl⟩
    exact D x y (pack x WX) (pack y WY)
  exact ⟨ES,EC⟩

theorem complete (p q : Row) (l k j : Nat) {a b : Value} {X Y : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X) (HY : Center a b Y)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Supply (derivativeName p q l k j a b X Y) ∧ Cauchy (derivativeName p q l k j a b X Y) := by
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O H HY
  refine CompletedHornerArithmetic0055.completed DS DC _ (fun u U => ?_)
  obtain ⟨i,I,rfl⟩ := List.mem_map.mp U
  exact completeEntry p q l k i N O H G

private theorem packed (f : Nat → Family) (g : Nat → Value) {i : Nat}
    (H : ∀ j, Late (f j) i (g j)) (xs : List Nat) :
    LateList i (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (H x) ih

theorem witness (p q : Row) (l k j : Nat) {a b x y : Value} {X Y : Family} {i t : Nat}
    (T : i≤t) (WX : InWindow x a b) (WY : InWindow y a b)
    (CX : Close (Int.ofNat t+1) X (constant x)) (CY : Close (Int.ofNat t+1) Y (constant y)) :
    Late (derivativeName p q l k j a b X Y) i
      (FiniteHornerModulus.eval (disp x y) (rational p q l k j x)) :=
  CompletedHornerArithmetic0055.witness ⟨t,T,x,y,WX,WY,CX,CY,rfl⟩ _ _
    (packed _ _ (fun _ => ⟨t,T,x,x,WX,WX,CX,CX,rfl⟩) _)


/-- A separate finite rational readout agrees with the independently
    sampled Horner name. Exact equivalence is required only once the
    original sampling guards hold. -/
theorem compare (p q : Row) (l k j : Nat) {a b : Value} {X Y : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X) (HY : Center a b Y)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (f : Value → Value → Value)
    (A : NamedIncrementTransport0045.EventuallySame a b X Y f
      (fun x y => FiniteHornerModulus.eval (disp x y) (rational p q l k j x))) :
    Supply (evaluate a b f X Y) ∧ Cauchy (evaluate a b f X Y) ∧
      Agree (evaluate a b f X Y) (derivativeName p q l k j a b X Y) := by
  obtain ⟨DS,DC⟩ := complete p q l k j N O H HY G
  have FS : Supply (evaluate a b f X Y) := NamedBivariatePolynomial0030.supply O H HY
  obtain ⟨s,S⟩ := A
  have modeled (i : Nat) (J : s≤i) (v : Value) (V : Late (evaluate a b f X Y) i v) :
      ∃ z, Late (derivativeName p q l k j a b X Y) i z ∧ Same v z := by
    obtain ⟨t,T,x,y,WX,WY,CX,CY,rfl⟩ := V
    exact ⟨_,witness p q l k j T WX WY CX CY,S t (Nat.le_trans J T) x y WX WY CX CY⟩
  have FC : Cauchy (evaluate a b f X Y) := by
    intro j J
    obtain ⟨d,D⟩ := DC j J
    refine ⟨max s d,fun u v U V E => ?_⟩
    obtain ⟨u',UU,C⟩ := modeled _ (Nat.le_max_left ..) u U
    obtain ⟨v',VV,T⟩ := modeled _ (Nat.le_max_left ..) v V
    exact D u' v' (RelationalTail.lower_cutoff (Nat.le_max_right ..) UU)
      (RelationalTail.lower_cutoff (Nat.le_max_right ..) VV) (GaugeReplay.carrySep T C E)
  refine ⟨FS,FC,(RelationalTail.same_iff FS DS FC DC).mpr (JoinAudit.exact_enough FS DS FC DC ?_)⟩
  intro i
  obtain ⟨v,V⟩ := FS (max s i)
  obtain ⟨z,Z,E⟩ := modeled _ (Nat.le_max_left ..) v V
  exact ⟨v,z,RelationalTail.lower_cutoff (Nat.le_max_right ..) V,
    RelationalTail.lower_cutoff (Nat.le_max_right ..) Z,E⟩


def evaluatedDerivative (p q : Row) (l k j : Nat) (x y : Value) : Value :=
  FiniteHornerModulus.eval (disp x y)
    (FiniteHornerDerivative.derivative (RationalJetPrefix0055.jet (slots q k x) (slots p l x) (j+1)))

theorem agreeDerivative (p q : Row) (l k j : Nat) {a b : Value} {X Y : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X) (HY : Center a b Y)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Supply (evaluate a b (evaluatedDerivative p q l k j) X Y) ∧
    Cauchy (evaluate a b (evaluatedDerivative p q l k j) X Y) ∧
    Agree (evaluate a b (evaluatedDerivative p q l k j) X Y) (derivativeName p q l k j a b X Y) := by
  apply compare p q l k j N O H HY G
  refine ⟨0,fun _ _ x y _ _ _ _ => ?_⟩
  unfold evaluatedDerivative
  rw [TaylorJetDerivative0150.coefficientwise]
  rfl


/-- Transfer a uniform rational differentiation estimate, if proved
    separately, to independently sampled completed derivative names. -/
theorem transferError (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {n L : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X) (HY : Center a b Y)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (f : Value → Value → Value) (CF : Cauchy (evaluate a b f X Y)) (LP : 0<L)
    (E : ∀ m x y, InWindow x a b → InWindow y a b →
      GeometricNames0100.Error m L (evaluatedDerivative p q l k m x y) (f x y)) :
    ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m → Close j (derivativeName p q l k m a b X Y) (evaluate a b f X Y) := by
  apply CofinalError0105.converge _ _ (fun m => (complete p q l k m N O H HY G).2) CF LP
  intro m i
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O H (SignedOrderCore.positive i)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (SignedOrderCore.positive i)
  have W := witness p q l k m (Nat.le_refl i) ⟨WX,VX⟩ ⟨WY,VY⟩ CX CY
  have R : evaluatedDerivative p q l k m x y =
    FiniteHornerModulus.eval (disp x y) (rational p q l k m x) := by
    unfold evaluatedDerivative
    rw [TaylorJetDerivative0150.coefficientwise]
    rfl
  exact ⟨_,_,R.symm ▸ W,⟨i,Nat.le_refl _,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩,E m x y ⟨WX,VX⟩ ⟨WY,VY⟩⟩

#print axioms complete
#print axioms witness
#print axioms compare
#print axioms agreeDerivative
#print axioms transferError
end CoefficientPole.CompletedDerivativeJet0150
