import MasonActualStockGcd1315
import MasonDerivativeQuotient1310
import MasonStockQuotientDegree
set_option autoImplicit false
namespace CoefficientPole.MasonRawEuclid
open ListDegree (lastDegree last_exact coefficients diffList)
open IntegerDegree (Degree)
open IntegerRowArithmetic (plus plus_coeff)
open IntegerPseudoEuclid (combine constant_bezout)
open ActualStockGcd (derivativeCommon)
open MasonCertificateCheck (sameRows sameRows_exact)

def scan (p : List Int) : Option {n : Nat // Degree (coefficients p) n} :=
  match h : lastDegree p with
  | none => none
  | some j => some ⟨j,(last_exact p j).mp h⟩

def positiveScan (p : List Int) : Option {n : Nat // Degree (coefficients p) (n+1)} :=
  match h : lastDegree p with
  | some (i+1) => some ⟨i,(last_exact p _).mp h⟩
  | _ => none

structure Output (a b c : List Int) where
  sourceDegree : Nat
  aReduced : Nat
  bReduced : Nat
  cReduced : Nat
  sourceDegree_exact : Degree (coefficients c) sourceDegree
  aReduced_exact : Degree (coefficients (derivativeCommon a).original.q) aReduced
  bReduced_exact : Degree (coefficients (derivativeCommon b).original.q) bReduced
  cReduced_exact : Degree (coefficients (derivativeCommon c).original.q) cReduced
  add_exact : ∀ k, coefficients c k = coefficients a k + coefficients b k
  pair_guard : StockPolynomialPacking.Bezout a b
  strict : sourceDegree < aReduced+bReduced+cReduced

/-- Input contains no stock, factor, quotient, cofactor, or supplied degree witness. -/
def check (a b c : List Int) : Option (Output a b c) := do
  if agree : sameRows c (plus a b) = true then
    let rel : ∀ k,coefficients c k = coefficients a k+coefficients b k :=
      fun k => ((sameRows_exact _ _).mp agree k).trans (plus_coeff _ _ k)
    let ab := (combine a b).row
    if one : lastDegree ab = some 0 then
      let source := constant_bezout a b ((last_exact ab 0).mp one)
      let A := derivativeCommon a
      let B := derivativeCommon b
      let C := derivativeCommon c
      let da ← positiveScan a
      let db ← positiveScan b
      let dc ← scan c
      let aD := StockQuotientDegree.derivativeDegrees a ⟨da.1+1,da.2.2⟩
      let bD := StockQuotientDegree.derivativeDegrees b ⟨db.1+1,db.2.2⟩
      let cD := StockQuotientDegree.derivativeDegrees c ⟨dc.1,dc.2.2⟩
      let proof := DerivativeQuotient.quotient_budget _ _ _ _ _ _
        da.2 db.2 dc.2 rel source A B C aD.divisorExact bD.divisorExact cD.divisorExact
        aD.quotientExact bD.quotientExact cD.quotientExact
      pure ⟨dc.1,aD.quotient,bD.quotient,cD.quotient,dc.2,aD.quotientExact,bD.quotientExact,
        cD.quotientExact,rel,source,proof⟩
    else none
  else none

/-- There are no hidden late rejects after the raw gates and source degree tests. -/
theorem accepts_of (a b c : List Int) {i j k : Nat}
    (h : sameRows c (plus a b) = true)
    (g : lastDegree (combine a b).row = some 0)
    (aD : lastDegree a = some (i+1)) (bD : lastDegree b = some (j+1))
    (cD : lastDegree c = some k) : ∃ o, check a b c = some o := by
  unfold check
  rw [dif_pos h]
  dsimp only
  rw [dif_pos g]
  have pos (p : List Int) (d : Nat) (e : lastDegree p = some (d+1)) :
      positiveScan p = some ⟨d,(last_exact p _).mp e⟩ := by
    unfold positiveScan
    split
    · rename_i n eq
      have same : n = d := Nat.succ.inj (Option.some.inj (eq.symm.trans e))
      subst n
      rfl
    · rename_i no
      exact False.elim (no d e)
  have all (p : List Int) (d : Nat) (e : lastDegree p = some d) :
      scan p = some ⟨d,(last_exact p _).mp e⟩ := by
    unfold scan
    split
    · rename_i en
      cases en.symm.trans e
    · rename_i j eq
      have same := Option.some.inj (eq.symm.trans e)
      subst j
      rfl
  rw [pos a i aD]
  change ∃ o, Option.bind (positiveScan b) _ = some o
  rw [pos b j bD]
  change ∃ o, Option.bind (scan c) _ = some o
  rw [all c k cD]
  exact ⟨_,rfl⟩

def readings {a b c : List Int} (o : Output a b c) : Nat × Nat × Nat × Nat :=
  (o.sourceDegree,o.aReduced,o.bReduced,o.cReduced)

theorem nonlinear_accepts :
    (check [1,0,-2,0,1] [0,0,4] [1,0,2,0,1]).map (fun o => readings o) =
      some (4,2,1,2) := by rfl

theorem malformed_sum_rejects :
    check [1,0,-2,0,1] [0,0,4] [1,0,3,0,1] = none := by rfl

theorem noncoprime_rejects :
    check [0,-1,1] [0,1] [0,0,1] = none := by rfl

#print axioms scan
#print axioms positiveScan
#print axioms check
#print axioms accepts_of
#print axioms nonlinear_accepts
#print axioms malformed_sum_rejects
#print axioms noncoprime_rejects
end CoefficientPole.MasonRawEuclid
