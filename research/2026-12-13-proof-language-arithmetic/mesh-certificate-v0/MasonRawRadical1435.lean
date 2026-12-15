import MasonYunRawSquarefree1430
import MasonRawAlias1330
set_option autoImplicit false
namespace CoefficientPole.MasonRawRadical
open ListDegree (coefficients diffList lastDegree)
open IntegerRowArithmetic (product)
open IntegerDegree (Degree)
open StockPolynomialPacking (Bezout)
open MasonRawAlias (Gate)
open StockSquarefree (Squarefree)
open DerivativeQuotient (inheritBezoutClean sourceACClean)

abbrev quotient (p : List Int) := (ActualStockGcd.derivativeCommon p).original.q
abbrev radicalProduct (a b c : List Int) := product (product (quotient a) (quotient b)) (quotient c)

/-- Extends the exact same raw report with proof-carrying squarefree
    quotients and their actual pairwise-coprime product. -/
structure Output (a b c : List Int) where
  original : MasonRawAllDegreesClean.Output a b c
  aSquarefree : Squarefree (quotient a)
  bSquarefree : Squarefree (quotient b)
  cSquarefree : Squarefree (quotient c)
  ab : Bezout (quotient a) (quotient b)
  ac : Bezout (quotient a) (quotient c)
  bc : Bezout (quotient b) (quotient c)
  productExact : Degree (coefficients (radicalProduct a b c))
    (original.da.quotient+original.db.quotient+original.dc.quotient)
  productSquarefree : Squarefree (radicalProduct a b c)

def augment {a b c : List Int} (o : MasonRawAllDegreesClean.Output a b c) :
    Output a b c := by
  have az := MasonYunRawSquarefree.actual a ⟨o.da.source,o.da.sourceExact.2⟩
  have bz := MasonYunRawSquarefree.actual b ⟨o.db.source,o.db.sourceExact.2⟩
  have cz := MasonYunRawSquarefree.actual c ⟨o.dc.source,o.dc.sourceExact.2⟩
  let A := (ActualStockGcd.derivativeCommon a).original
  let B := (ActualStockGcd.derivativeCommon b).original
  let C := (ActualStockGcd.derivativeCommon c).original
  have c1 := sourceACClean o.summed o.guarded
  have c2 := sourceACClean (fun k=>(o.summed k).trans (PairArithmetic.comm _ _))
    (RationalLinearBezout.swap o.guarded)
  -- The raw quotients are not generally source divisors over the integers,
  -- so lift an exact stock divisibility receipt from the symmetric product identity.
  have sym {p g : List Int} (r : StockPolynomialPacking.Divides g p) :
      StockPolynomialPacking.Divides r.q p := by
    refine ⟨r.stock,r.live,g,?_⟩
    apply IntegerRowArithmetic.eval_identifies
    intro x
    have e := FinitePolynomialPacking.eval_identical _ _ r.exact x
    rw [IntegerRowArithmetic.scale_eval,IntegerRowArithmetic.product_eval] at e
    rw [IntegerRowArithmetic.scale_eval,IntegerRowArithmetic.product_eval,PairArithmetic.timesComm (IntegerSynthetic.eval x r.q)]
    exact e
  let x := inheritBezoutClean (sym A) (sym B) o.guarded
  let y := inheritBezoutClean (sym A) (sym C) c1
  let z := inheritBezoutClean (sym B) (sym C) c2
  exact ⟨o,az,bz,cz,x,y,z,FiniteFactorDegrees.product_degree
      (FiniteFactorDegrees.product_degree o.da.quotientExact o.db.quotientExact) o.dc.quotientExact,
      StockSquarefree.product_squarefree
        (StockSquarefree.product_squarefree az bz (StockSquarefree.clean_guard x)) cz
        (StockSquarefree.clean_guard (RationalLinearBezout.product_left y z))⟩

/-- Raw a,b,c are the only inputs; proof attachment cannot add a new reject. -/
def check (a b c : List Int) : Option (Output a b c) :=
  (MasonRawAllDegreesClean.check a b c).map augment

def report {a b c : List Int} (o : Output a b c) : Nat×Nat×Nat×Nat :=
  MasonRawAllDegreesClean.read o.original

theorem raw_unchanged (a b c : List Int) :
    (check a b c).map report =
      (MasonRawAllDegreesClean.check a b c).map MasonRawAllDegreesClean.read := by
  unfold check
  cases MasonRawAllDegreesClean.check a b c <;> rfl

theorem exact_gate {a b c : List Int} : (∃ o,check a b c=some o) ↔ Gate a b c := by
  constructor
  · intro ⟨o,h⟩
    unfold check at h
    cases e : MasonRawAllDegreesClean.check a b c with
    | none =>
      rw [e] at h
      cases h
    | some t => exact MasonRawAlias.sound e
  · intro g
    obtain ⟨o,h⟩ := MasonRawAlias.complete g
    unfold check
    rw [h]
    exact ⟨augment o,rfl⟩

theorem nonlinear_actual :
    (check [1,0,-2,0,1] [0,0,4] [1,0,2,0,1]).map report = some (4,2,4,5) :=
  by rfl

#print axioms augment
#print axioms check
#print axioms raw_unchanged
#print axioms exact_gate
#print axioms nonlinear_actual
end CoefficientPole.MasonRawRadical
