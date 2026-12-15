import MasonWholeBasisInvariant1500
import MasonStockReducedProperties1450
set_option autoImplicit false
namespace CoefficientPole.MasonCrossStockRatio
open MasonRawMultiplicityBasis (Basis powers)
open MasonStripScale (Rel)
open ListDegree (coefficients)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (scale_coeff)
open IntegerVanishing (nonzero_factor product_nonzero)
open SignedOrderCore PairArithmetic

private theorem cancelRight {k a b : Int} (live : k≠0) (h : a*k=b*k) : a=b := by
  have z : (a-b)*k=0 := by rw [subTimes,h,Int.sub_eq_add_neg,inverse]
  have q := congrArg (·+b) ((nonzero_factor live).mp z)
  change (a-b)+b=0+b at q
  rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm 0,Int.add_zero] at q
  exact q

private theorem swap4 (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

/-- A cross-stock input change produces the exact relative change of the
    recombination ratio. There is no assertion the numeric stocks themselves
    are unchanged when the source polynomial is rescaled. -/
theorem cross {p q : List Int} (hp : Live p) (R : Rel p q)
    (A : Basis p) (B : Basis q) (rows : A.rows=B.rows) :
    (R.s*A.r)*B.l=(R.t*B.r)*A.l := by
  obtain ⟨k,nz⟩ := hp
  let M := coefficients (powers 1 A.rows) k
  have a : A.l*coefficients p k=A.r*M :=
    (scale_coeff _ _ _).symm.trans ((A.coeff k).trans (scale_coeff _ _ _))
  have b : B.l*coefficients q k=B.r*M := by
    have h := (scale_coeff _ _ _).symm.trans ((B.coeff k).trans (scale_coeff _ _ _))
    rw [←rows] at h
    exact h
  have liveM : M≠0 := by
    intro Z
    rw [Z,Int.mul_zero] at a
    exact product_nonzero A.liveL nz a
  apply cancelRight liveM
  calc
    ((R.s*A.r)*B.l)*M = (R.s*B.l)*(A.r*M) := by rw [slide (R.s*A.r) B.l,swap4]
    _ = (R.s*B.l)*(A.l*coefficients p k) := congrArg ((R.s*B.l)*·) a.symm
    _ = (B.l*A.l)*(R.s*coefficients p k) := by
      rw [timesComm R.s B.l,swap4]
    _ = (B.l*A.l)*(R.t*coefficients q k) := congrArg ((B.l*A.l)*·) (R.eq k)
    _ = (R.t*A.l)*(B.l*coefficients q k) := by
      rw [timesComm B.l A.l,swap4,timesComm A.l R.t]
    _ = (R.t*A.l)*(B.r*M) := congrArg ((R.t*A.l)*·) b
    _ = ((R.t*B.r)*A.l)*M := by rw [swap4,←slide (R.t*B.r)]

theorem actual {p q : List Int} (hp : Live p) (R : Rel p q) {A : Basis p} {B : Basis q}
    (left : MasonNormalizedBasis.compute p=some A) (right : MasonNormalizedBasis.compute q=some B) :
    (R.s*A.r)*B.l=(R.t*B.r)*A.l := by
  apply cross hp R A B
  have e := MasonWholeBasisInvariant.normalized R
  rw [left,right] at e
  exact Option.some.inj e

theorem positive_alias_demo :
    (MasonNormalizedBasis.compute [2,-2,-2,2,0,0]).map MasonNormalizedBasis.summary =
      some ([[1,1],[-1,1]],1,2) := rfl

theorem negative_alias_demo :
    (MasonNormalizedBasis.compute [-3,3,3,-3]).map MasonNormalizedBasis.summary =
      some ([[1,1],[-1,1]],1,-3) := rfl

#print axioms cross
#print axioms actual
#print axioms positive_alias_demo
#print axioms negative_alias_demo
end CoefficientPole.MasonCrossStockRatio
