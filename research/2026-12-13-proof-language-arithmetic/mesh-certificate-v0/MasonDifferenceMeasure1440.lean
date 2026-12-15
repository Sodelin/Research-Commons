import MasonRawNestedDifference1440
set_option autoImplicit false
namespace CoefficientPole.StockDifferenceMeasure
open IntegerPseudoEuclid (Live)
open ListDegree (lastDegree last_exact coefficients)
open StockDerivativeStrip (next constant_readout)
open MasonRawNestedRadicals (Q adjacent)
open StockNestedDifference (difference)
open IntegerDegree (Degree)

def reads (p : List Int) (hp : Live p) :
    StockQuotientDegree.Degrees (adjacent p hp) :=
  let raw := StockQuotientDegree.derivativeDegrees p hp
  StockQuotientDegree.recover (adjacent p hp) ⟨raw.quotient,raw.quotientExact.2⟩

theorem exact_split (p : List Int) (hp : Live p) :
    let D := reads p hp
    lastDegree (Q p)=some D.source ∧
    lastDegree (Q (next p))=some D.divisor ∧
    lastDegree (difference p hp)=some D.quotient ∧ D.quotient=D.source-D.divisor := by
  let D := reads p hp
  exact ⟨(last_exact _ _).mpr D.sourceExact,
    (last_exact _ _).mpr D.divisorExact,
    (last_exact _ _).mpr D.quotientExact,StockQuotientDegree.quotient_sub _ D⟩

theorem neutral_of_equal (p : List Int) (hp : Live p)
    (e : lastDegree (Q p)=lastDegree (Q (next p))) :
    let f := difference p hp
    coefficients f 0≠0 ∧ ∀ x,IntegerSynthetic.eval x f=coefficients f 0 := by
  let R := reads p hp
  have H := exact_split p hp
  have S := Option.some.inj (H.1.symm.trans (e.trans H.2.1))
  have Z : R.quotient=0 := H.2.2.2.trans (congrArg (fun d=>d-R.divisor) S |>.trans (Nat.sub_self R.divisor))
  have d : Degree (coefficients (difference p hp)) 0 := Z ▸ R.quotientExact
  exact ⟨d.2,constant_readout d⟩

#print axioms exact_split
#print axioms neutral_of_equal
end CoefficientPole.StockDifferenceMeasure
