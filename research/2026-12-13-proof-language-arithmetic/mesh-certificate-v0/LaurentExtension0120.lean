import LaurentThroughPole0120
import LaurentRegularCenter0120
set_option autoImplicit false
namespace CoefficientPole.LaurentExtension0120
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open MetricChart (Close)
open NamedContinuity (Center)
open NamedGraph (Agree)
open CompletedTaylorRemainder0055 (remainderName)
open TaylorRemainderLimit0100 (coefficientName)
open LaurentRegularLimit0115 (principal)
open NamedBivariatePolynomial0030 (evaluate)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open IsolatedPoleGuard0035 (Apart)

theorem atIsolatedRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (O : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    (K : OrderAt q a b X k) (I : ∀ Z, RootAt q a b Z → Agree Z X) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      Agree (remainderName p q 0 k k u v X X) (coefficientName p q 0 k k u v X) ∧
      (∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Supply (remainderName p q 0 k k u v X Y) ∧ Cauchy (remainderName p q 0 k k u v X Y) ∧
        Close e (remainderName p q 0 k k u v X Y) (coefficientName p q 0 k k u v X)) ∧
      (∃ d : Int, 0<d ∧ ∀ Y, Center u v Y → Close d X Y → Apart X Y →
        Supply (remainderName p q 0 k k u v X Y) ∧
        Agree (PrimitiveIncrement.difference (evaluate u v (NamedSynchronized0020.normalized p q 0) X Y)
          (principal p q 0 k u v X Y)) (remainderName p q 0 k k u v X Y)) := by
  obtain ⟨u,v,n,A,B,C,D',K',N,G,P,E,F⟩ := LaurentRegularCenter0120.chart p q k Q O D K I
  obtain ⟨d,R,T⟩ := LaurentThroughPole0120.exactRemainder p q k N (SignedOrderCore.weak B) D' K' G
  exact ⟨u,v,A,B,C,D'.1,E,F,d,R,fun Y HY XY AP => T Y HY XY AP (P Y HY AP)⟩

#print axioms atIsolatedRoot
end CoefficientPole.LaurentExtension0120
