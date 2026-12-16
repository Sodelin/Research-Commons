import ControlledQuotientJets0050
set_option autoImplicit false
namespace CoefficientPole.PoleJetAtRoot0050
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open RelationalTail (Family Supply Cauchy)
open NamedBivariatePolynomial0030 (evaluate)
open HigherQuotientRemainder0050 (slots coefficient)

 /-- One strict rational localization, with no requested order in the
     choice of window. Every finite coefficient then has a supplied
     Cauchy completion at the same named algebraic center. -/
theorem allCoefficients (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      ∀ j : Nat, let C := evaluate u v (fun x _ => coefficient (slots q k x) (slots p l x) j) X X
       Supply C ∧ Cauchy C := by
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q
    (SignedOrderCore.weak AB) D K
  exact ⟨u,v,A,T AB,C,fun j => ControlledQuotientJets0050.completed p q l k j Z B W G⟩

#print axioms allCoefficients
end CoefficientPole.PoleJetAtRoot0050
