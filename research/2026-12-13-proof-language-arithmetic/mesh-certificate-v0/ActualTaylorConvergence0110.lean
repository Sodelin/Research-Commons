import CompletedTaylorConvergence0110
import CompletedTaylorAtRoot0110
import CompletedConvergenceAlias0110
set_option autoImplicit false
namespace CoefficientPole.ActualTaylorConvergence0110
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center clip)
open RelationalTail (Family)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open SymbolicLeadingReceipt0000 (stockSlot)
open SignedOrderCore PairArithmetic
open NamedBivariatePolynomial0030 (evaluate)
open CofinalError0105 (prefixName)
open CompletedConvergenceAlias0110 (Converges)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix)
open SymbolicResidual0015 (disp)
open SquarefreeGuardTransfer (mag)

theorem actual (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k)
    (engine : ∀ n : Int, 0<n → ∃ r L : Int, 0<r ∧ 0<L ∧
      ∀ m x y, InWindow x a b → InWindow y a b → r*mag (disp x y).v < (disp x y).d →
      RationalProgram.Away n (suffix q k x y) → RationalProgram.Away n (suffix q k x x) →
      GeometricNames0100.Error m L (FiniteHornerModulus.eval (disp x y)
        (RationalJetPrefix0055.jet (HigherQuotientRemainder0050.slots q k x)
         (HigherQuotientRemainder0050.slots p 0 x) m)) (quotient (suffix p 0) (suffix q k) x y)) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∃ r : Int, 0<r ∧ ∀ Y, Center u v Y → Close r X Y →
        Converges (prefixName p q 0 k u v X Y)
          (evaluate u v (NamedLeadingBivariate0010.leading p q k) X Y) ∧
        (NamedMultiplicity2315.TailAway q u v Y →
          Converges (prefixName p q 0 k u v X Y)
            (evaluate u v (NamedSynchronized0020.normalized p q k) X Y)) := by
  obtain ⟨s,t,n,A,B,C,T,W,N,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q (weak AB) D K
  have ST := T AB
  have inc (x : Value) (J : InWindow x s t) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have FF (f : Row) := NamedRootWindow2230.root_iff f a b s t X inc (weak AB) B D.1 W
  have L : OrderAt q s t X k :=
    ⟨fun i J => (FF _).mp (K.1 i J),fun J => K.2 ((FF _).mpr J)⟩
  have R := (FF q).mp D
  obtain ⟨u,v,E,F,H,CX,Result⟩ := CompletedTaylorConvergence0110.fromRoot p q 0 k Q ST R L
    (fun n N => let ⟨r,L,RP,LP,T⟩ := engine n N; ⟨r,L,RP,LP,fun m x y WX WY => T m x y (inc x WX) (inc y WY)⟩)
  have inclusion (x : Value) (J : InWindow x u v) : InWindow x s t :=
    ⟨Spike.Stack.transV E J.1,Spike.Stack.transV J.2 H⟩
  have GU := CompletedConvergenceAlias0110.retainNamedGuard G inclusion
  have RR (f : Row) := NamedRootWindow2230.root_iff f s t u v X inclusion B (weak F) W CX
  have LO : OrderAt q u v X k :=
    ⟨fun i J => (RR _).mp (L.1 i J),fun J => L.2 ((RR _).mpr J)⟩
  obtain ⟨r,RP,REG⟩ := CompletedSuffixQuotient0030.regularized p q k N (weak F) CX GU
  obtain ⟨m,MP,RAW⟩ := CompletedConvergenceAlias0110.onPunctured p q k N (weak F) ((RR q).mp R) LO GU
  refine ⟨u,v,Spike.Stack.transV A E,F,Spike.Stack.transV H C,CX,max r m,Int.lt_of_lt_of_le RP
    (Int.le_max_left ..),fun Y HY XY => ?_⟩
  obtain ⟨CS,CC⟩ := REG Y HY (clip RP (Int.le_max_left ..) XY)
  have AL := PoleDerivativeAlias0045.alias p q k CC
  have SS := NamedBivariatePolynomial0030.supply
    (F:=quotient (suffix p 0) (suffix q k)) (weak F) CX HY
  have T' := CompletedConvergenceAlias0110.changeLimit SS AL (Result Y HY)
  exact ⟨T',fun D' => RAW Y HY (clip MP (Int.le_max_right ..) XY) D' T'⟩

theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∃ r : Int, 0<r ∧ ∀ Y, Center u v Y → Close r X Y →
        Converges (prefixName p q 0 k u v X Y)
          (evaluate u v (NamedLeadingBivariate0010.leading p q k) X Y) ∧
        (NamedMultiplicity2315.TailAway q u v Y →
          Converges (prefixName p q 0 k u v X Y)
            (evaluate u v (NamedSynchronized0020.normalized p q k) X Y)) :=
  actual p q k Q AB D K (RationalGeometricError0110.engine p q 0 k a b)

#print axioms atRoot
#print axioms actual
end CoefficientPole.ActualTaylorConvergence0110
