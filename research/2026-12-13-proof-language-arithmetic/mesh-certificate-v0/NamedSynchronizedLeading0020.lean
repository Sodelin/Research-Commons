import SynchronizedRelative0020
import NamedResidualUniform0020
set_option autoImplicit false
namespace CoefficientPole.NamedSynchronizedLeading0020
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree)
open SymbolicLeadingReceipt0000 (stockSlot)
open WindowOscillation (InWindow)

theorem fixed (q : Row) (k : Nat) {a b : Value} {X : Family}
    (K : OrderAt q a b X k) : SynchronizedRelative0020.FixedResidual q k a b X := by
  intro y Y e E
  obtain ⟨i,I⟩ := NamedResidualUniform0020.fixedYResidualNear q k
    (SymbolicShift0000.atNamedRoot q k K).1 e E
  exact ⟨Int.ofNat i+1,Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide),fun x A B => I x y A Y B⟩

/-- At an original named root of known positive order, the actual
    rational normalized readings have a supplied Cauchy completion
    under proof-derived denominator-relative center refinement. -/
theorem actual (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      Supply (NamedSynchronized0020.family p q k u v X) ∧
      Cauchy (NamedSynchronized0020.family p q k u v X) ∧
      Agree (NamedSynchronized0020.family p q k u v X)
        (ReducedCompletionAgreement2330.raw p (stockSlot q k) u v X) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (H : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A H.1,Spike.Stack.transV H.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun j J => (F (derivativeRow q j)).mp (K.1 j J),fun H => K.2 ((F _).mpr H)⟩
  exact ⟨u,v,A,T AB,C,SynchronizedRelative0020.completion p q k Z G (T AB)
    ((F q).mp D) Q (fixed q k L)⟩

#print axioms fixed
#print axioms actual
end CoefficientPole.NamedSynchronizedLeading0020
