import MasonBasisRestock1445
set_option autoImplicit false
namespace CoefficientPole.MasonStockRatioReduce
open MasonRawMultiplicityBasis (Basis)
open IntegerRowArithmetic
open ListDegree (coefficients)
open SignedOrderCore PairArithmetic

private theorem cancelLeft {k a b : Int} (live : k≠0) (h : k*a=k*b) : a=b := by
  have z : (a-b)*k=0 := by
    rw [subTimes,timesComm a k,timesComm b k,h,Int.sub_eq_add_neg,inverse]
  have q := congrArg (·+b) ((IntegerVanishing.nonzero_factor live).mp z)
  change (a-b)+b=0+b at q
  rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm 0,Int.add_zero] at q
  exact q

def cancelExact {p : List Int} (B : Basis p) (k l r : Int)
    (live : k≠0) (el : k*l=B.l) (er : k*r=B.r) : Basis p := by
  refine ⟨B.rows,B.squarefree,B.pairwise,l,r,?_,?_,?_⟩
  · intro z
    rw [z,Int.mul_zero] at el
    exact B.liveL el.symm
  · intro z
    rw [z,Int.mul_zero] at er
    exact B.liveR er.symm
  · intro i
    apply cancelLeft live
    rw [scale_coeff,scale_coeff,←slide,←slide,el,er]
    exact (scale_coeff _ _ _).symm.trans ((B.coeff i).trans (scale_coeff _ _ _))

def cancelStock {p : List Int} (B : Basis p) (k : Int)
    (live : k≠0) (dl : k∣B.l) (dr : k∣B.r) :
    Basis p :=
  cancelExact B k (B.l/k) (B.r/k) live (Int.mul_ediv_cancel' dl) (Int.mul_ediv_cancel' dr)

def content (a b : Int) : Nat := Nat.gcd a.natAbs b.natAbs

def reduce {p : List Int} (B : Basis p) : Basis p :=
  cancelStock B (content B.l B.r)
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr B.liveL))))
    (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
    (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))

theorem keep_rows {p : List Int} (B : Basis p) : (reduce B).rows=B.rows := rfl

#print axioms cancelExact
#print axioms cancelStock
#print axioms reduce
#print axioms keep_rows
end CoefficientPole.MasonStockRatioReduce
