import CompletedPoleIdentity0035
import PuncturedLimitUnique0035
set_option autoImplicit false
namespace CoefficientPole.CompletedPoleExtension0035
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open NamedContinuity (Center)
open RelationalTail (Family Supply Cauchy)
open MetricChart (Close)
open WindowOscillation (InWindow)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedBivariatePolynomial0030 (evaluate)
open NamedGraph (Agree)

local notation "Raw" => NamedSynchronized0020.normalized
local notation "Reg" => NamedLeadingBivariate0010.leading
local notation "Stock" => ReducedCompletionAgreement2330.raw

/-- A single local construction: the regularized pole read admits the exact
    center, takes the stocked coefficient there, and agrees at each admitted
    punctured completed input with the normalized original formula. -/
theorem extension (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      Supply (evaluate u v (Reg p q k) X X) ∧
      Agree (evaluate u v (Reg p q k) X X) (Stock p (stockSlot q k) u v X) ∧
      ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Supply (evaluate u v (Reg p q k) X Y) ∧ Cauchy (evaluate u v (Reg p q k) X Y) ∧
        (NamedMultiplicity2315.TailAway q u v Y →
          Supply (evaluate u v (Raw p q k) X Y) ∧ Cauchy (evaluate u v (Raw p q k) X Y) ∧
          Agree (evaluate u v (Raw p q k) X Y) (evaluate u v (Reg p q k) X Y)) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (derivativeRow q i)).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  have R := (F q).mp D
  have V := SignedOrderCore.weak (T AB)
  obtain ⟨CS,_,CA⟩ := NamedLeadingTail0015.completion p q k Z G V R.1
     (Y:=evaluate u v (Reg p q k) X X) (fun _ _ H => H)
  obtain ⟨m,M,H⟩ := CompletedSuffixQuotient0030.regularized p q k Z V R.1 G
  obtain ⟨n,N,J⟩ := CompletedPoleIdentity0035.agree p q k Z V R L G
  let t := max m n
  refine ⟨u,v,A,T AB,C,CS,CA,t,Int.lt_of_lt_of_le M (Int.le_max_left ..),fun Y CY CYX => ?_⟩
  obtain ⟨YS,YC⟩ := H Y CY (NamedContinuity.clip M (Int.le_max_left ..) CYX)
  refine ⟨YS,YC,fun TG => ?_⟩
  obtain ⟨RS,RC,_,_,RA⟩ := J Y CY (NamedContinuity.clip N (Int.le_max_right ..) CYX)
    (CompletedSampleMargin0030.ofTailAway q TG)
  exact ⟨RS,RC,RA⟩

#print axioms extension
end CoefficientPole.CompletedPoleExtension0035
