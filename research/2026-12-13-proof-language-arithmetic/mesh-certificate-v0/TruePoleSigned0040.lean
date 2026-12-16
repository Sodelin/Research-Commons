import NearbySignedLeading0040
set_option autoImplicit false
namespace CoefficientPole.TruePoleSigned0040
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open MetricChart (Close)
open NamedContinuity (Center)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open WindowOscillation (InWindow)
open NamedBivariatePolynomial0030 (evaluate)
open NonzeroLeadingPole0040 (PositiveTail NegativeTail)
local notation "Raw" => NamedSynchronized0020.normalized

theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) (P : ¬RootAt p a b X) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      ∃ d m : Int, 0<d ∧ 0<m ∧
        ((∀ Y, Center u v Y → Close m X Y → NamedMultiplicity2315.TailAway q u v Y →
          PositiveTail d (evaluate u v (Raw p q k) X Y)) ∨
         (∀ Y, Center u v Y → Close m X Y → NamedMultiplicity2315.TailAway q u v Y →
          NegativeTail d (evaluate u v (Raw p q k) X Y))) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (derivativeRow q i)).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  have R := (F q).mp D
  have PA := (OriginalRootReduction2340.classifyAtOriginal
    (OriginalRootReduction2340.basisFromLive q Q) p B R).resolve_left (fun Y => P ((F p).mpr Y))
  obtain ⟨d,m,DP,MP,H⟩ := NearbySignedLeading0040.nearby p q k Z B R L PA G
  refine ⟨u,v,A,T AB,C,d,m,DP,MP,?_⟩
  exact H.elim
    (fun A => Or.inl (fun Y HY CY TY => A Y HY CY (CompletedSampleMargin0030.ofTailAway q TY)))
    (fun A => Or.inr (fun Y HY CY TY => A Y HY CY (CompletedSampleMargin0030.ofTailAway q TY)))
#print axioms atRoot
end CoefficientPole.TruePoleSigned0040
