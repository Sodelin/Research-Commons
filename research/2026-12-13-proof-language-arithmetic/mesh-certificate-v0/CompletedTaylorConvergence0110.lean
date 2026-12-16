import ContractedNamedChart0105
import CofinalError0105
import RationalResidualGrowth0105
set_option autoImplicit false
namespace CoefficientPole.CompletedTaylorConvergence0110
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open RelationalTail (Family)
open MetricChart (Close)
open WindowOscillation (InWindow)
open RationalProgram (Away)
open NamedLeadingBivariate0010 (suffix suffixControl)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open CofinalError0105 (prefixName)
open GeometricNames0100 (Error)
open HigherQuotientRemainder0050 (slots)
open SquarefreeGuardTransfer (mag)
open SymbolicResidual0015 (disp)

theorem guard {a b : Value} {q : Row} {k : Nat} {n : Int} (N : 0<n)
    (G : ∀ x y, InWindow x a b → InWindow y a b → Away n (suffix q k x y)) :
    BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n := by
  apply (BernsteinLocalMargin2140.named_away_iff _ _ _ _).mpr
  intro x W
  exact SquarefreeGuardTransfer.same_away N
    (AdjacentSplice.same_trans (NamedLeadingBivariate0010.diagonal q k x) (MasonGuardPacket.readPacket _ _))
    (G x x W W)

theorem assemble (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {n L : Int}
    (N : 0<n) (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y)
    (G : ∀ x y, InWindow x a b → InWindow y a b → Away n (suffix q k x y))
    (L0 : 0<L)
    (E : ∀ m x y, InWindow x a b → InWindow y a b →
      Error m L (FiniteHornerModulus.eval (disp x y)
        (RationalJetPrefix0055.jet (slots q k x) (slots p l x) m)) (quotient (suffix p l) (suffix q k) x y)) :
    ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m →
      Close j (prefixName p q l k a b X Y m) (evaluate a b (quotient (suffix p l) (suffix q k)) X Y) := by
  have T := NamedBivariateGuard0030.completion O HX HY (suffixControl p l) (suffixControl q k) N
    ⟨0, by rintro _ ⟨t,_,x,y,WX,WY,_,_,rfl⟩; exact G x y WX WY⟩
  exact CofinalError0105.transfer p q l k N O HX HY (guard N G) _ T.2 L0 E


/-- Any rational error engine on the original window can be run on one
    sufficiently contracted chart. The fixed guard is obtained before asking
    the engine how much contraction it needs. -/
theorem fromRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k)
    (engine : ∀ n : Int, 0<n → ∃ r L : Int, 0<r ∧ 0<L ∧
      ∀ m x y, InWindow x a b → InWindow y a b → r*mag (disp x y).v < (disp x y).d →
      Away n (suffix q k x y) → Away n (suffix q k x x) →
      Error m L (FiniteHornerModulus.eval (disp x y)
        (RationalJetPrefix0055.jet (slots q k x) (slots p l x) m)) (quotient (suffix p l) (suffix q k) x y)) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∀ Y, Center u v Y → ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m →
      Close j (prefixName p q l k u v X Y m) (evaluate u v (quotient (suffix p l) (suffix q k)) X Y) := by
  obtain ⟨u,v,n,A,_,B,T,W,N,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q (SignedOrderCore.weak AB) D K
  have N2 := Int.mul_pos (SignedOrderCore.positive 1) N
  obtain ⟨r,L,R,LP,E⟩ := engine (2*n) N2
  obtain ⟨s,t,C,U,F,H,J⟩ := ContractedNamedChart0105.chart q k (T AB) W N R G
  have AC := Spike.Stack.transV A C
  have FB := Spike.Stack.transV F B
  have restrict (x : Value) (W : InWindow x s t) : InWindow x a b :=
    ⟨Spike.Stack.transV AC W.1,Spike.Stack.transV W.2 FB⟩
  refine ⟨s,t,AC,U,FB,H,fun Y HY => ?_⟩
  exact assemble p q l k N2 (SignedOrderCore.weak U) H HY (fun x y WX WY => (J x y WX WY).2) LP
    (fun m x y WX WY => E m x y (restrict x WX) (restrict y WY) (J x y WX WY).1
      (J x y WX WY).2 (J x x WX WX).2)

#print axioms guard
#print axioms assemble
#print axioms fromRoot
end CoefficientPole.CompletedTaylorConvergence0110
