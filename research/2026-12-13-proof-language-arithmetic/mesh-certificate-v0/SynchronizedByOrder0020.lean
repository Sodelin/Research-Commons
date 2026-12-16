import SynchronizedRelative0020
import NamedResidualUniform0020
set_option autoImplicit false
namespace CoefficientPole.SynchronizedByOrder0020
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Cauchy Supply)
open NamedGraph (Agree)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open SymbolicLeadingReceipt0000 (stockSlot)

theorem completion (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : CutAudit.lt a b)
    (H : RootAt q a b X) (Q : IntegerPseudoEuclid.Live q.num)
    (K : OrderAt q a b X k) (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Supply (NamedSynchronized0020.family p q k a b X) ∧ Cauchy (NamedSynchronized0020.family p q k a b X) ∧
      Agree (NamedSynchronized0020.family p q k a b X) (ReducedCompletionAgreement2330.raw p (stockSlot q k) a b X) := by
  apply SynchronizedRelative0020.completion p q k N G O H Q
  intro y WY e E
  obtain ⟨i,T⟩ := NamedResidualUniform0020.fixedYResidualNear q k (SymbolicShift0000.atNamedRoot q k K).1 e E
  exact ⟨Int.ofNat i+1,show 0 < Int.ofNat i+1 from SignedOrderCore.positive i,fun x WX C => T x y WX WY C⟩

#print axioms completion
end CoefficientPole.SynchronizedByOrder0020
