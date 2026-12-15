import MasonRawAllDegreesClean1330
import MasonGcdAlias1325
set_option autoImplicit false
namespace CoefficientPole.MasonRawReportAlias
open ListDegree (lastDegree last_exact)
open StockQuotientDegree (Degrees)
open ActualStockGcd (derivativeCommon)
open ActualStockGcdAlias (Alias scan_alias derivative_quotient_alias)
open MasonRawAllDegreesClean (check Output)

private theorem degreePair {p q : List Int} (e : Alias p q)
    (P : Degrees (derivativeCommon p).original)
    (Q : Degrees (derivativeCommon q).original) :
    P.source = Q.source ∧ P.quotient = Q.quotient := by
  have a := ((last_exact p P.source).mpr P.sourceExact).symm.trans
    ((scan_alias e).trans ((last_exact q Q.source).mpr Q.sourceExact))
  have b := ((last_exact _ P.quotient).mpr P.quotientExact).symm.trans
    ((derivative_quotient_alias e ⟨P.source,P.sourceExact.2⟩ ⟨Q.source,Q.sourceExact.2⟩).trans
      ((last_exact _ Q.quotient).mpr Q.quotientExact))
  exact ⟨Option.some.inj a,Option.some.inj b⟩

theorem output_alias {a b c a' b' c' : List Int} (A : Alias a a') (B : Alias b b') (C : Alias c c')
    (o : Output a b c) (o' : Output a' b' c') : MasonRawAllDegreesClean.read o = MasonRawAllDegreesClean.read o' := by
  have r := degreePair A o.da o'.da
  have s := degreePair B o.db o'.db
  have t := degreePair C o.dc o'.dc
  unfold MasonRawAllDegreesClean.read
  rw [r.1,s.1,t.1,r.2,s.2,t.2]

#print axioms output_alias
end CoefficientPole.MasonRawReportAlias
