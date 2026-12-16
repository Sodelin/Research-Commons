import CofinalError0105
import ContractedNamedChart0105
set_option autoImplicit false
namespace CoefficientPole.CompletedConvergenceAlias0110
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedGraph (Agree)
open RelationalTail (Family Supply)
open NamedContinuity (Center)
open MetricChart (Close)
open SignedOrderCore PairArithmetic
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open WindowOscillation (InWindow)

def Converges (P : Nat → Family) (L : Family) :=
  ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m → Close j (P m) L

theorem changeLimit {P : Nat → Family} {L R : Family}
    (S : Supply L) (A : Agree L R) (H : Converges P L) : Converges P R := by
  intro j J
  have B := mulPos (positive 1) J
  obtain ⟨d,D⟩ := H (2*j) B
  exact ⟨d,fun m M => NamedContinuity.join S (D m M) (NamedContinuity.close_of_agree A B)⟩

theorem onPunctured (p q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : RootAt q a b X) (K : OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y → NamedMultiplicity2315.TailAway q a b Y →
      let P := CofinalError0105.prefixName p q 0 k a b X Y
      Converges P (evaluate a b (NamedLeadingBivariate0010.leading p q k) X Y) →
      Converges P (evaluate a b (NamedSynchronized0020.normalized p q k) X Y) := by
  obtain ⟨m,M,T⟩ := CompletedPoleIdentity0035.agree p q k N O H K G
  refine ⟨m,M,fun Y HY E A => ?_⟩
  obtain ⟨_,_,S,_,G'⟩ := T Y HY E (CompletedSampleMargin0030.ofTailAway q A)
  exact changeLimit S ⟨G'.2,G'.1⟩

theorem stockHead {q : Row} {k : Nat} {x y : Value} {n : Int} (N : 0<n)
    (H : RationalProgram.Away n (NamedLeadingBivariate0010.suffix q k x y)) :
    RationalProgram.Away n (FiniteHornerModulus.eval (SymbolicResidual0015.disp x y)
      (HigherQuotientRemainder0050.slots q k x)) :=
  SquarefreeGuardTransfer.same_away N (HigherQuotientRemainder0050.evalSlots q k x y).symm H

theorem retainNamedGuard {p : Row} {a b u v : Value} {n : Int}
    (H : BernsteinLocalMargin2140.NamedAway p a b n)
    (I : ∀ x, InWindow x u v → InWindow x a b) :
    BernsteinLocalMargin2140.NamedAway p u v n :=
  (BernsteinLocalMargin2140.named_away_iff p u v n).mpr
    (fun x W => (BernsteinLocalMargin2140.named_away_iff p a b n).mp H x (I x W))

theorem allCentersClose {a b : Value} {X : Family} (O : WindowSlope.le a b)
    {j : Int} (J : 0<j) (H : ∀ x, InWindow x a b → Close (2*j) X (NamedGraph.constant x)) :
    ∀ Y, Center a b Y → Close j X Y := by
  intro Y CY
  obtain ⟨y,W,V,C⟩ := NamedContinuity.approximate O CY (mulPos (positive 1) J)
  have S : Supply (NamedGraph.constant y) := fun i => ⟨y,i,Nat.le_refl _,rfl⟩
  exact NamedContinuity.join S (H y ⟨W,V⟩) (NamedContinuity.reverse C)

#print axioms allCentersClose
#print axioms changeLimit
#print axioms onPunctured
#print axioms stockHead
#print axioms retainNamedGuard
end CoefficientPole.CompletedConvergenceAlias0110
