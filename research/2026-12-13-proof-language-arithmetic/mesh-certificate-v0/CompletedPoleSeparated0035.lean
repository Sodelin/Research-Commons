import CompletedPoleIdentity0035
import IsolatedPoleGuard0035
set_option autoImplicit false
namespace CoefficientPole.CompletedPoleSeparated0035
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
open SignedOrderCore PairArithmetic

local notation "Raw" => NamedSynchronized0020.normalized
local notation "Reg" => NamedLeadingBivariate0010.leading

/-- A rational separator and certified isolation yield the puncture
    guard for arbitrary completed inputs, not just algebraic ones. -/
theorem extension (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k)
    (Iso : ∀ Z, RootAt q a b Z → Agree Z X) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y → IsolatedPoleGuard0035.Apart X Y →
        Supply (evaluate u v (Raw p q k) X Y) ∧ Cauchy (evaluate u v (Raw p q k) X Y) ∧
        Supply (evaluate u v (Reg p q k) X Y) ∧ Cauchy (evaluate u v (Reg p q k) X Y) ∧
        Agree (evaluate u v (Raw p q k) X Y) (evaluate u v (Reg p q k) X Y) := by
  have O := weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (derivativeRow q i)).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  have R := (F q).mp D
  have H : ∀ Y, RootAt q u v Y → Agree Y X := by
    intro Y DY
    have CY : Center a b Y := ⟨DY.1.1,DY.1.2.1,
      fun x XA => DY.1.2.2.1 _ (Int.lt_of_not_ge
        (fun UX => Int.not_le_of_gt XA (Spike.Stack.transV A UX))),
      fun x BX => DY.1.2.2.2 _ (Int.lt_of_not_ge
        (fun XV => Int.not_le_of_gt BX (Spike.Stack.transV XV C)))⟩
    exact Iso Y ((NamedRootWindow2230.root_iff q a b u v Y I O B CY DY.1).mpr DY)
  obtain ⟨m,M,E⟩ := CompletedPoleIdentity0035.agree p q k Z B R L G
  refine ⟨u,v,A,T AB,C,m,M,fun Y CY NY Sep => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,G'⟩ := IsolatedPoleGuard0035.guard q B W CY H Sep
  exact E Y CY NY (CompletedSampleMargin0030.ofTailAway q G')

#print axioms extension
end CoefficientPole.CompletedPoleSeparated0035
