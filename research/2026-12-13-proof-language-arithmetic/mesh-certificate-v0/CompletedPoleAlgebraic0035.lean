import CompletedPoleIdentity0035
set_option autoImplicit false
namespace CoefficientPole.CompletedPoleAlgebraic0035
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open NamedContinuity (Center)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedBivariatePolynomial0030 (evaluate)

local notation "Raw" => NamedSynchronized0020.normalized
local notation "Reg" => NamedLeadingBivariate0010.leading

theorem apartForAlgebraic (q t : Row) (Q : IntegerPseudoEuclid.Live t.num)
    {a b : Value} {Y : Family} (O : WindowSlope.le a b)
    (H : RootAt t a b Y) (R : ¬RootAt q a b Y) :
    CompletedPuncturedOuter0030.SampleAway q a b Y := by
  have A := OriginalRootReduction2340.classifyAtOriginal (OriginalRootReduction2340.basisFromLive t Q) q O H
  exact CompletedSampleMargin0030.ofTailAway q (A.resolve_left R)

/-- An algebraic puncture is certified by its own live carrier and its
    failure to be a q-root. No separate numerical margin is an input. -/
theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      ∃ m : Int, 0<m ∧ ∀ Y (t : Row), IntegerPseudoEuclid.Live t.num →
        RootAt t u v Y → ¬RootAt q u v Y → Close m X Y →
        Supply (evaluate u v (Raw p q k) X Y) ∧ Cauchy (evaluate u v (Raw p q k) X Y) ∧
        Supply (evaluate u v (Reg p q k) X Y) ∧ Cauchy (evaluate u v (Reg p q k) X Y) ∧
        Agree (evaluate u v (Raw p q k) X Y) (evaluate u v (Reg p q k) X Y) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (derivativeRow q i)).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  obtain ⟨m,M,E⟩ := CompletedPoleIdentity0035.agree p q k Z B ((F q).mp D) L G
  exact ⟨u,v,A,T AB,C,m,M,fun Y t T HY R CY => E Y HY.1 CY (apartForAlgebraic q t T B HY R)⟩

#print axioms apartForAlgebraic
#print axioms atRoot
end CoefficientPole.CompletedPoleAlgebraic0035
