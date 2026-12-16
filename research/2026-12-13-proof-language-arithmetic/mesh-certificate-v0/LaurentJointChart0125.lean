import CompletedTwoMargin0125
import LaurentExtension0120
import CompletedTaylorAtRoot0110
set_option autoImplicit false
namespace CoefficientPole.LaurentJointChart0125
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open MetricChart (Close)
open NamedContinuity (Center clip)
open NamedGraph (Agree)
open CompletedTaylorRemainder0055 (remainderName)
open TaylorRemainderLimit0100 (coefficientName)
open LaurentRegularLimit0115 (principal)
open CompletedLaurentSplit0115 (regular inversePower)
open NamedBivariatePolynomial0030 (evaluate)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open IsolatedPoleGuard0035 (Apart)
open NamedMultiplicity2315 (TailAway)
open SymbolicLeadingReceipt0000 (stockSlot)
open BernsteinLocalMargin2140 (NamedAway)
open CompletedConvergenceAlias0110 (Converges)
open CofinalError0105 (prefixName)
open WindowOscillation (InWindow)

def LocalGuard : Prop :=
  ∀ (q : Row) (k : Nat) (a b : Value) (X : Family) (n : Int),
    0<n → WindowSlope.le a b → RootAt q a b X → OrderAt q a b X k →
    NamedAway (stockSlot q k) a b n →
    ∃ d : Int, 0<d ∧ ∀ Y, Center a b Y → Close d X Y → Apart X Y → TailAway q a b Y

abbrev raw (p q : Row) (u v : Value) (X Y : Family) :=
  evaluate u v (NamedSynchronized0020.normalized p q 0) X Y

abbrev rest (p q : Row) (k : Nat) (u v : Value) (X Y : Family) :=
  remainderName p q 0 k k u v X Y

/-- The only remaining local input is a quantitative raw-denominator guard
    derived from the exact root order. All convergence, agreement, and
    extension statements below use the same contracted chart. -/
theorem compose (G0 : LocalGuard) (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      Agree (rest p q k u v X X) (coefficientName p q 0 k k u v X) ∧
      (∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Supply (rest p q k u v X Y) ∧ Cauchy (rest p q k u v X Y) ∧
        Close e (rest p q k u v X Y) (coefficientName p q 0 k k u v X)) ∧
      (∃ d : Int, 0<d ∧ ∀ Y, Center u v Y → Close d X Y → Apart X Y →
        TailAway q u v Y ∧
        Converges (fun m => RealLinear.product (prefixName p q 0 k u v X Y m) (inversePower u v X Y k))
          (raw p q u v X Y) ∧
        Agree (PrimitiveIncrement.difference (raw p q u v X Y) (principal p q 0 k u v X Y))
          (rest p q k u v X Y) ∧
        Converges (fun m => regular p q 0 k m u v X Y) (rest p q k u v X Y)) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨s,t,n,A,B,C,H,W,N,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have inside (x : Value) (J : InWindow x s t) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b s t X inside O B D.1 W
  have Ds := (F q).mp D
  have Ks : OrderAt q s t X k :=
    ⟨fun i J => (F _).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  obtain ⟨u,v,U,V,E,CX,T⟩ := CompletedTaylorAtRoot0110.atRoot p q 0 k Q (H AB) Ds Ks
  have W' := SignedOrderCore.weak V
  have inc (x : Value) (J : InWindow x u v) : InWindow x s t :=
    ⟨Spike.Stack.transV U J.1,Spike.Stack.transV J.2 E⟩
  have FF (f : Row) := NamedRootWindow2230.root_iff f s t u v X inc B W' W CX
  have Du := (FF q).mp Ds
  have Ku : OrderAt q u v X k :=
    ⟨fun i J => (FF _).mp (Ks.1 i J),fun J => Ks.2 ((FF _).mpr J)⟩
  have Gu := CompletedConvergenceAlias0110.retainNamedGuard G inc
  obtain ⟨a0,A0,Guard⟩ := G0 q k u v X n N W' Du Ku Gu
  obtain ⟨a1,A1,Reg⟩ := CompletedSuffixQuotient0030.regularized p q k N W' CX Gu
  obtain ⟨a2,A2,Raw⟩ := CompletedConvergenceAlias0110.onPunctured p q k N W' Du Ku Gu
  obtain ⟨a3,A3,Exact⟩ := LaurentThroughPole0120.exactRemainder p q k N W' Du Ku Gu
  obtain ⟨a4,A4,Rest⟩ := LaurentThroughPole0120.convergesToRemainder p q k N W' Du Ku Gu
  let d := max a0 (max a1 (max a2 (max a3 a4)))
  have L0 : a0≤d := Int.le_max_left ..
  have L1 : a1≤d := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have L2 : a2≤d := Int.le_trans (Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)) (Int.le_max_right ..)
  have L3 : a3≤d := Int.le_trans (Int.le_trans (Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..))
    (Int.le_max_right ..)) (Int.le_max_right ..)
  have L4 : a4≤d := Int.le_trans (Int.le_trans (Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..))
    (Int.le_max_right ..)) (Int.le_max_right ..)
  obtain ⟨CenterValue,Continuous⟩ := LaurentRegularCenter0120.center p q k N W' CX Gu
  refine ⟨u,v,Spike.Stack.transV A U,V,Spike.Stack.transV E C,CX,CenterValue,Continuous,
    d,Int.lt_of_lt_of_le A0 L0,fun Y HY XY AY => ?_⟩
  have FY := Guard Y HY (clip A0 L0 XY) AY
  obtain ⟨_,CC⟩ := Reg Y HY (clip A1 L1 XY)
  have Alias := PoleDerivativeAlias0045.alias p q k CC
  have SS := NamedBivariatePolynomial0030.supply
    (F:=NamedBivariateGuard0030.quotient (NamedLeadingBivariate0010.suffix p 0)
      (NamedLeadingBivariate0010.suffix q k)) W' CX HY
  have RegSeries := CompletedConvergenceAlias0110.changeLimit SS Alias (T Y HY)
  have RawSeries := Raw Y HY (clip A2 L2 XY) FY RegSeries
  obtain ⟨dp,DP,Gp⟩ := CompletedDisplacementMargin0115.latePower (a:=u) (b:=v) CX.1 HY.1 AY k
  have Laurent := LaurentCompleted0115.atPuncture p q k W' CX HY (CompletedSampleMargin0030.ofTailAway q FY) DP Gp RawSeries
  have LL := LaurentRegularLimit0115.converges p q 0 k N W' CX HY AY Gu Laurent
  exact ⟨FY,Laurent,(Exact Y HY (clip A3 L3 XY) AY FY).2,
    Rest Y HY (clip A4 L4 XY) AY FY LL⟩

/-- Local guard follows from multiplicity, not an isolation hypothesis. -/
theorem derived : LocalGuard :=
  fun q k _ _ _ _ N O D K G => CompletedTwoMargin0125.completed q k O D.1 K N G

/-- All assertions of `compose`, now with no local guard premise. -/
theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      Agree (rest p q k u v X X) (coefficientName p q 0 k k u v X) ∧
      (∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Supply (rest p q k u v X Y) ∧ Cauchy (rest p q k u v X Y) ∧
        Close e (rest p q k u v X Y) (coefficientName p q 0 k k u v X)) ∧
      (∃ d : Int, 0<d ∧ ∀ Y, Center u v Y → Close d X Y → Apart X Y →
        TailAway q u v Y ∧
        Converges (fun m => RealLinear.product (prefixName p q 0 k u v X Y m) (inversePower u v X Y k))
          (raw p q u v X Y) ∧
        Agree (PrimitiveIncrement.difference (raw p q u v X Y) (principal p q 0 k u v X Y))
          (rest p q k u v X Y) ∧
        Converges (fun m => regular p q 0 k m u v X Y) (rest p q k u v X Y)) :=
  compose derived p q k Q AB D K

#print axioms compose
#print axioms derived
#print axioms atRoot
end CoefficientPole.LaurentJointChart0125
