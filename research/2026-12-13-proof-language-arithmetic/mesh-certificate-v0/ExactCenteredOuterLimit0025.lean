import FixedPoleReading0025
import SynchronizedTerminal0025
set_option autoImplicit false
namespace CoefficientPole.ExactCenteredOuterLimit0025
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedGraph (constant)
open MetricChart (Close)
open RelationalTail (Family Supply Cauchy)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open SymbolicLeadingReceipt0000 (stockSlot)

 /-- Complete the center displacement at each fixed punctured rational input.
     These completed values, not a chosen sequence of paired samples, converge
     to the leading coefficient as the punctured rational input approaches. -/
theorem outer (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b)
    (H : RootAt q a b X) (K : OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (j : Int) (J : 0<j) :
    ∃ m : Nat, ∀ y, InWindow y a b → Close (Int.ofNat m+1) X (constant y) →
       (read q y).v≠0 →
       Supply (FixedPoleReading0025.name p q k y a b X) ∧
       Cauchy (FixedPoleReading0025.name p q k y a b X) ∧
       Close j (FixedPoleReading0025.name p q k y a b X)
         (ReducedCompletionAgreement2330.raw p (stockSlot q k) a b X) := by
  obtain ⟨m,s,T⟩ := SynchronizedTerminal0025.terminal p q k N O H K G j J
  refine ⟨m,fun y WY CY DY => ?_⟩
  obtain ⟨_,S,C⟩ := FixedPoleReading0025.complete p q k y DY O H.1
  refine ⟨S,C,?_⟩
  obtain ⟨t,P,U⟩ := T y WY CY DY
  obtain ⟨r,E⟩ := oneRep P
  change t=Int.ofNat r+1 at E
  refine ⟨max r s,?_⟩
  rintro _ v ⟨i,I,x,WX,CX,rfl⟩ V
  have F : t ≤ Int.ofNat i+1 := by
    rw [E]
    exact Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_max_left ..) I)) _
  have V' := RelationalTail.lower_cutoff (Nat.le_max_right ..) V
  exact U x v WX (NamedContinuity.clip P F CX) V'

theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      ∀ j : Int, 0<j → ∃ m : Nat, ∀ y, InWindow y u v →
        Close (Int.ofNat m+1) X (constant y) → (read q y).v≠0 →
        Supply (FixedPoleReading0025.name p q k y u v X) ∧
        Cauchy (FixedPoleReading0025.name p q k y u v X) ∧
        Close j (FixedPoleReading0025.name p q k y u v X)
          (ReducedCompletionAgreement2330.raw p (stockSlot q k) u v X) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (NamedDerivativeOrder2320.derivativeRow q i)).mp (K.1 i J),
      fun J => K.2 ((F _).mpr J)⟩
  exact ⟨u,v,A,T AB,C,fun j J => outer p q k Z (SignedOrderCore.weak (T AB)) ((F q).mp D) L G j J⟩

#print axioms atRoot
#print axioms outer
end CoefficientPole.ExactCenteredOuterLimit0025
