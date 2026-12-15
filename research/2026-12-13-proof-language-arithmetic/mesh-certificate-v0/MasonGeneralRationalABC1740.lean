import MasonSparseSupportCheck1700
import MasonReportAlgebra1630
set_option autoImplicit false
namespace CoefficientPole.MasonGeneralRationalABC
open IntegerRowArithmetic (scale scale_coeff plus plus_coeff)
open ListDegree (coefficients lastDegree last_exact)
open StockPolynomialPacking (Bezout)
open IntegerPseudoEuclid (combine)
open IntegerVanishing (product_nonzero)
open MasonStripScale (Rel scaled gcd_read)
open MasonStripRunScale (source_scan)
open PairArithmetic SignedOrderCore

structure Row where
  num : List Int
  den : Int
  live : den≠0

structure Triple where
  a : Row
  b : Row
  c : Row

abbrev den (T : Triple) : Int := T.a.den*(T.b.den*T.c.den)
abbrev fa (T : Triple) : Int := T.b.den*T.c.den
abbrev fb (T : Triple) : Int := T.a.den*T.c.den
abbrev fc (T : Triple) : Int := T.a.den*T.b.den

abbrev A (T : Triple) := scale (fa T) T.a.num
abbrev B (T : Triple) := scale (fb T) T.b.num
abbrev C (T : Triple) := scale (fc T) T.c.num

theorem den_live (T : Triple) : den T≠0 := product_nonzero T.a.live (product_nonzero T.b.live T.c.live)

def aRel (T : Triple) : Rel T.a.num (A T) := scaled (product_nonzero T.b.live T.c.live) (scale_coeff _ _)
def bRel (T : Triple) : Rel T.b.num (B T) := scaled (product_nonzero T.a.live T.c.live) (scale_coeff _ _)
def cRel (T : Triple) : Rel T.c.num (C T) := scaled (product_nonzero T.a.live T.b.live) (scale_coeff _ _)

abbrev WeightedSum (T : Triple) : Prop :=
  ∀ k,fc T*coefficients T.c.num k=fa T*coefficients T.a.num k+fb T*coefficients T.b.num k

/-- The rational claim is explicit: equality after common stock,
    stocked coprimality of the numerator first two rows, three live
    numerators, and positive degree in at least one summand. -/
abbrev Criterion (T : Triple) : Prop :=
  WeightedSum T ∧ Nonempty (Bezout T.a.num T.b.num) ∧
    ∃ i j k : Nat,lastDegree T.a.num=some i ∧ lastDegree T.b.num=some j ∧
      lastDegree T.c.num=some k ∧ 0<i+j

theorem sum_iff (T : Triple) :
    WeightedSum T ↔ ∀ k,coefficients (C T) k=coefficients (plus (A T) (B T)) k := by
  constructor <;> intro H k
  · rw [plus_coeff,scale_coeff,scale_coeff,scale_coeff]
    exact H k
  · have W := H k
    rw [plus_coeff,scale_coeff,scale_coeff,scale_coeff] at W
    exact W

/-- Scaling the two independent numerator rows may change scalar
    content but does not affect whether the Euclidean gcd has degree 0. -/
theorem guard_iff (T : Triple) {i : Nat} (D : lastDegree T.a.num=some i) :
    lastDegree (combine (A T) (B T)).row=some 0 ↔ Nonempty (Bezout T.a.num T.b.num) := by
  have E := gcd_read (aRel T) (bRel T) ⟨i,((last_exact _ _).mp D).2⟩
  constructor
  · intro H
    exact ⟨IntegerPseudoEuclid.constant_bezout _ _ ((last_exact _ _).mp (E.trans H))⟩
  · intro ⟨H⟩
    exact E.symm.trans (StockSquarefree.clean_guard H)

theorem gate_iff (T : Triple) : MasonRawAlias.Gate (A T) (B T) (C T) ↔ Criterion T := by
  constructor
  · rintro ⟨s,g,i,j,k,ai,bj,ck,p⟩
    have a := (source_scan (aRel T)).trans ai
    have b := (source_scan (bRel T)).trans bj
    have c := (source_scan (cRel T)).trans ck
    exact ⟨(sum_iff T).mpr ((MasonCertificateCheck.sameRows_exact _ _).mp s),
      (guard_iff T a).mp g,i,j,k,a,b,c,p⟩
  · rintro ⟨s,g,i,j,k,a,b,c,p⟩
    exact ⟨(MasonCertificateCheck.sameRows_exact _ _).mpr ((sum_iff T).mp s),
      (guard_iff T a).mpr g,i,j,k,(source_scan (aRel T)).symm.trans a,
      (source_scan (bRel T)).symm.trans b,(source_scan (cRel T)).symm.trans c,p⟩

abbrev Report (T : Triple) := MasonSparseSupportCheck.Report (A T) (B T) (C T)
def compute (T : Triple) : Option (Report T) := MasonSparseSupportCheck.compute (A T) (B T) (C T)

theorem exact (T : Triple) : (∃ O,compute T=some O) ↔ Criterion T := by
  rw [←gate_iff T,←MasonRawRadical.exact_gate]
  constructor
  · rintro ⟨O,H⟩
    have E := MasonSparseSupportCheck.unchanged (A T) (B T) (C T)
    change (compute T).map MasonSparseSupportCheck.Report.proof = _ at E
    rw [H] at E
    exact ⟨O.proof,E.symm⟩
  · rintro ⟨O,H⟩
    unfold compute MasonSparseSupportCheck.compute
    rw [H]
    exact ⟨MasonSparseSupportCheck.augment O,rfl⟩

theorem degreeA (T : Triple) (O : Report T) :
    lastDegree T.a.num=some O.proof.original.da.source :=
  (source_scan (aRel T)).trans ((last_exact _ _).mpr O.proof.original.da.sourceExact)

theorem degreeB (T : Triple) (O : Report T) :
    lastDegree T.b.num=some O.proof.original.db.source :=
  (source_scan (bRel T)).trans ((last_exact _ _).mpr O.proof.original.db.sourceExact)

theorem degreeC (T : Triple) (O : Report T) :
    lastDegree T.c.num=some O.proof.original.dc.source :=
  (source_scan (cRel T)).trans ((last_exact _ _).mpr O.proof.original.dc.sourceExact)

#print axioms sum_iff
#print axioms guard_iff
#print axioms gate_iff
#print axioms exact
#print axioms degreeA
end CoefficientPole.MasonGeneralRationalABC
