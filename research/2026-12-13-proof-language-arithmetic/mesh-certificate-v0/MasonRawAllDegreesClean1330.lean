import MasonRawEuclid1320
import MasonAllQuotientDegreesClean1330
set_option autoImplicit false
namespace CoefficientPole.MasonRawAllDegreesClean
open ListDegree (coefficients lastDegree last_exact)
open IntegerDegree (Degree)
open IntegerRowArithmetic (plus plus_coeff)
open IntegerPseudoEuclid (combine constant_bezout)
open ActualStockGcd (derivativeCommon)
open MasonCertificateCheck (sameRows sameRows_exact)
open StockQuotientDegree (derivativeDegrees)
open MasonRawEuclid (scan)

structure Output (a b c : List Int) where
  da : StockQuotientDegree.Degrees (derivativeCommon a).original
  db : StockQuotientDegree.Degrees (derivativeCommon b).original
  dc : StockQuotientDegree.Degrees (derivativeCommon c).original
  guarded : StockPolynomialPacking.Bezout a b
  summed : ∀ k,coefficients c k=coefficients a k+coefficients b k
  strict : let total := da.quotient+db.quotient+dc.quotient
           da.source<total ∧ db.source<total ∧ dc.source<total

def check (a b c : List Int) : Option (Output a b c) := do
  if eq : sameRows c (plus a b) = true then
    let rel := fun k => ((sameRows_exact _ _).mp eq k).trans (plus_coeff _ _ k)
    if guard : lastDegree (combine a b).row = some 0 then
      let ab := constant_bezout a b ((last_exact _ _).mp guard)
      let da ← MasonRawEuclid.scan a
      let db ← MasonRawEuclid.scan b
      let dc ← MasonRawEuclid.scan c
      let A := derivativeDegrees a ⟨da.1,da.2.2⟩
      let B := derivativeDegrees b ⟨db.1,db.2.2⟩
      let C := derivativeDegrees c ⟨dc.1,dc.2.2⟩
      if pos : 0 < A.source+B.source then
        let result := MasonAllQuotientDegreesClean.all_degrees_clean _ _ _ _ _ _
          A.sourceExact B.sourceExact C.sourceExact rel ab
          (derivativeCommon a) (derivativeCommon b) (derivativeCommon c)
          A.divisorExact B.divisorExact C.divisorExact A.quotientExact B.quotientExact C.quotientExact pos
        pure ⟨A,B,C,ab,rel,result⟩
      else none
    else none
  else none

def read {a b c : List Int} (o : Output a b c) : Nat × Nat × Nat × Nat :=
  (o.da.source,o.db.source,o.dc.source,o.da.quotient+o.db.quotient+o.dc.quotient)

theorem one_constant_left :
    (check [1] [0,1] [1,1]).map (fun o => read o) = some (0,1,1,2) := by rfl
theorem one_constant_right :
    (check [0,1] [1] [1,1]).map (fun o => read o) = some (1,0,1,2) := by rfl
theorem one_constant_sum :
    (check [0,1] [1,-1] [1]).map (fun o => read o) = some (1,1,0,2) := by rfl
theorem all_constant :
    check [1] [2] [3] = none := by rfl

#print axioms check
#print axioms one_constant_left
#print axioms one_constant_right
#print axioms one_constant_sum
#print axioms all_constant
end CoefficientPole.MasonRawAllDegreesClean
