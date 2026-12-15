import MasonIntegralCanonicalLcm1650
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralLcmAgreement
open ListDegree (coefficients)
open StockPolynomialContent (content content_live)
open IntegerRowArithmetic (scale scale_coeff)
open MasonGaussSigned (PosLead)
open MasonStripScale (Rel flip)
open MasonStripRunScale (trans)
open MasonCompactReport (Output compute)
open PairArithmetic SignedOrderCore

private theorem sameScalar {s t x y : Int} (ns : s≠0) (nt : t≠0)
    (X : 0<x) (Y : 0<y) (H : s*x=t*y) (E : s.natAbs=t.natAbs) : s=t := by
  cases s with
  | ofNat a =>
    cases t with
    | ofNat b => exact congrArg Int.ofNat E
    | negSucc b =>
      have p : 0<Int.ofNat a := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero (fun z=>ns (congrArg Int.ofNat z)))
      have plus := mulPos p X
      have neg := SignedOrderCore.scale Y (Int.negSucc_le_zero b)
      rw [Int.mul_zero,timesComm y] at neg
      exact False.elim (noLt neg (H ▸ plus))
  | negSucc a =>
    cases t with
    | ofNat b =>
      have p : 0<Int.ofNat b := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero (fun z=>nt (congrArg Int.ofNat z)))
      have plus := mulPos p Y
      have neg := SignedOrderCore.scale X (Int.negSucc_le_zero a)
      rw [Int.mul_zero,timesComm x] at neg
      exact False.elim (noLt neg (H.symm ▸ plus))
    | negSucc b => exact congrArg Int.negSucc (Nat.succ.inj E)

/-- No tight-storage hypothesis: coefficient aliases (including trailing
    zeroes) are permitted. Equal positive orientation and equal content
    kill all of the cross-scale ambiguity. -/
theorem coefficient_unique {p q : List Int} (P : PosLead p) (Q : PosLead q)
    (E : content p=content q) (R : Rel p q) (k : Nat) : coefficients p k=coefficients q k := by
  have C := MasonGaussClose.content_alias (p:=scale R.s p) (q:=scale R.t q)
    (fun i=>(scale_coeff _ _ _).trans ((R.eq i).trans (scale_coeff _ _ _).symm))
  rw [MasonGaussClose.signed_content,MasonGaussClose.signed_content,E] at C
  have n := Nat.pos_of_ne_zero (content_live (p:=q) ⟨Q.n,Q.deg.2⟩)
  have abs : R.s.natAbs=R.t.natAbs := Nat.eq_of_mul_eq_mul_left n (by
    rw [Nat.mul_comm (content q) R.s.natAbs,Nat.mul_comm (content q) R.t.natAbs]
    exact C)
  have eq := MasonStripScale.same_degree R P.deg Q.deg
  have orient := sameScalar R.ns R.nt P.lead (eq.symm ▸ Q.lead) (R.eq P.n) abs
  exact Int.eq_of_mul_eq_mul_left R.ns ((R.eq k).trans (congrArg (· * coefficients q k) orient.symm))

/-- The actual overlap compiler and independent raw Euclidean LCM
    agree at every coefficient, not just up to an unknown unit. -/
theorem euclidean {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) (k : Nat) :
    let C := MasonIntegralCanonicalLcm.candidate P Q
    let D := MasonIntegralLcm.compute (MasonCompactDomain.source_live P) (MasonCompactDomain.source_live Q)
    coefficients C.row k = coefficients D.row k := by
  let C := MasonIntegralCanonicalLcm.candidate P Q
  let HP := MasonCompactDomain.source_live P
  let HQ := MasonCompactDomain.source_live Q
  let D := MasonIntegralLcm.compute HP HQ
  let Z := MasonNormalizedBasis.canonicalRow _ (MasonActualCanonicalLcm.raw_live HP HQ)
  have Zp : PosLead Z.row := ⟨Z.index,Z.degree,Z.positive⟩
  have N : 0 < (Int.ofNat (Nat.lcm (content p) (content q)) : Int) := by
    apply Int.ofNat_lt.mpr
    apply Nat.pos_of_ne_zero
    intro z
    exact (content_live D.live) (D.content_exact.trans z)
  have H : PosLead D.row := MasonIntegralCanonicalLcm.scaleLead Zp N
  exact coefficient_unique C.leading H (C.content_exact.trans D.content_exact.symm)
    (trans (flip C.related) (trans (MasonActualCanonicalLcm.euclidean P Q) D.shape)) k

#print axioms coefficient_unique
#print axioms euclidean
end CoefficientPole.MasonIntegralLcmAgreement
