import TaylorRemainderLimit0100
import IndependentTaylorJet0055
import PoleDerivativeAlias0045
import CompletedPoleIdentity0035
set_option autoImplicit false
namespace CoefficientPole.TaylorPolePackage0100
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center clip)
open NamedGraph (Agree)
open MetricChart (Close)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open NamedBivariatePolynomial0030 (evaluate)
open WindowOscillation (InWindow)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open CompletedTaylorRemainder0055 (remainderName)
open TaylorRemainderLimit0100 (coefficientName)

local notation "Raw" => NamedSynchronized0020.normalized
local notation "Jet" => IndependentTaylorJet0055.retained

/-- One window and coefficient system for every finite order. For a fixed
    error and order, the normalized remainder approaches that exact next
    coefficient, with an independently assembled expansion of the
    completed regularized quotient. When the original formula is defined
    on the puncture, the same expansion equals its actual normalized name. -/
theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      ∀ j : Nat, ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Supply (Jet p q 0 k j u v X Y) ∧ Cauchy (Jet p q 0 k j u v X Y) ∧
        Agree (evaluate u v (quotient (suffix p 0) (suffix q k)) X Y) (Jet p q 0 k j u v X Y) ∧
        Close e (remainderName p q 0 k j u v X Y) (coefficientName p q 0 k j u v X) ∧
        (NamedMultiplicity2315.TailAway q u v Y →
          Agree (evaluate u v (Raw p q k) X Y) (Jet p q 0 k j u v X Y)) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (derivativeRow q i)).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  have R := (F q).mp D
  obtain ⟨a₀,A₀,IA⟩ := CompletedPoleIdentity0035.agree p q k Z B R L G
  refine ⟨u,v,A,T AB,C,fun j e E => ?_⟩
  obtain ⟨b₀,B₀,JB⟩ := IndependentTaylorJet0055.completed p q 0 k j Z B W G
  obtain ⟨c₀,C₀,LC⟩ := TaylorRemainderLimit0100.tends p q 0 k j Z B W G e E
  let m := max a₀ (max b₀ c₀)
  have am : a₀≤m := Int.le_max_left ..
  have bm : b₀≤m := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have cm : c₀≤m := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  refine ⟨m,Int.lt_of_lt_of_le A₀ am,fun Y HY YC => ?_⟩
  obtain ⟨JS,JC,JA⟩ := JB Y HY (clip B₀ bm YC)
  obtain ⟨_,_,RA⟩ := LC Y HY (clip C₀ cm YC)
  refine ⟨JS,JC,JA,RA,fun QA => ?_⟩
  obtain ⟨_,_,GS,GC,GA⟩ := IA Y HY (clip A₀ am YC) (CompletedSampleMargin0030.ofTailAway q QA)
  have E := PoleDerivativeAlias0045.alias p q k GC
  have V := NamedBivariatePolynomial0030.supply B W HY (F:=quotient (suffix p 0) (suffix q k))
  exact NamedGraph.trans GS GA (NamedGraph.trans V ⟨E.2,E.1⟩ JA)
#print axioms atRoot
end CoefficientPole.TaylorPolePackage0100
