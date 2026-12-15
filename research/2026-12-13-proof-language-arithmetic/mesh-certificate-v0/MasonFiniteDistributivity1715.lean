import MasonFiniteLatticeMeasures1710
set_option autoImplicit false
namespace CoefficientPole.MasonFiniteDistributivity
open MasonFiniteLattice (Row EqCoeff unitDivides)
open MasonLiveDistributivity (gcd lcm)
open MasonIntegralGcdTotal (alias zeroReceipt)
open MasonTotalLcmAlgebra (equivalent)
open ListDegree (coefficients)

abbrev gcdf (xs : List Row) := (MasonFiniteLattice.gcd xs).row
abbrev lcmf (xs : List Row) := (MasonFiniteLattice.lcm xs).row

theorem gcd_recode {p q r s : Row} (L : EqCoeff p q) (R : EqCoeff r s) :
    EqCoeff (gcd p r) (gcd q s) :=
  let a : MasonTotalDistributivity.Same p q := ⟨alias (fun k=>(L k).symm),alias L⟩
  let b : MasonTotalDistributivity.Same r s := ⟨alias (fun k=>(R k).symm),alias R⟩
  let h := MasonTotalDistributivity.gcd_recode a b
  equivalent (MasonTotalGcdAlgebra.normalized p r) (MasonTotalGcdAlgebra.normalized q s)
    h.forward h.backward

theorem gcd_unit (p : Row) : EqCoeff (gcd p [1]) [1] :=
  let T := MasonIntegralGcdTotal.compute p [1]
  equivalent (MasonTotalGcdAlgebra.normalized p [1]) (.inr ⟨MasonGaussSigned.one⟩)
    T.right (T.greatest (unitDivides p) (unitDivides [1]))

theorem lcm_zero (p : Row) : EqCoeff (lcm p []) [] :=
  MasonTotalDistributivity.lcm_zero_right p (fun _=>rfl)

/-- The actual total GCD distributes over any finite roster LCM.
    The empty list is included: GCD(p,1)=1. -/
theorem meet (p : Row) (xs : List Row) :
    EqCoeff (gcd p (lcmf xs)) (lcmf (xs.map (gcd p))) := by
  induction xs with
  | nil => exact gcd_unit p
  | cons q qs ih =>
    intro k
    change coefficients (gcd p (lcm q (lcmf qs))) k =
      coefficients (lcm (gcd p q) (lcmf (qs.map (gcd p)))) k
    exact (MasonTotalDistributivity.meet p q (lcmf qs) k).trans
      (MasonTotalLcmAlgebra.recode (fun _=>rfl) ih k)

/-- The actual total LCM distributes over any finite roster GCD.
    The empty list is included: LCM(p,0)=0. -/
theorem join (p : Row) (xs : List Row) :
    EqCoeff (lcm p (gcdf xs)) (gcdf (xs.map (lcm p))) := by
  induction xs with
  | nil => exact lcm_zero p
  | cons q qs ih =>
    intro k
    change coefficients (lcm p (gcd q (gcdf qs))) k =
      coefficients (gcd (lcm p q) (gcdf (qs.map (lcm p)))) k
    exact (MasonTotalDistributivity.join p q (gcdf qs) k).trans
      (gcd_recode (fun _=>rfl) ih k)

theorem gcd_map_recode (xs : List Row) (F H : Row→Row) (E : ∀ x,EqCoeff (F x) (H x)) :
    EqCoeff (gcdf (xs.map F)) (gcdf (xs.map H)) := by
  induction xs with
  | nil => exact fun _=>rfl
  | cons p ps ih => exact gcd_recode (E p) ih

theorem lcm_map_recode (xs : List Row) (F H : Row→Row) (E : ∀ x,EqCoeff (F x) (H x)) :
    EqCoeff (lcmf (xs.map F)) (lcmf (xs.map H)) := by
  induction xs with
  | nil => exact fun _=>rfl
  | cons p ps ih => exact MasonTotalLcmAlgebra.recode (E p) ih

theorem meet_right (xs : List Row) (p : Row) :
    EqCoeff (gcd (lcmf xs) p) (lcmf (xs.map (fun x=>gcd x p))) := by
  intro k
  exact (MasonTotalGcdAlgebra.comm (lcmf xs) p k).trans ((meet p xs k).trans
    (lcm_map_recode xs (gcd p) (fun x=>gcd x p) (MasonTotalGcdAlgebra.comm p) k))

theorem join_right (xs : List Row) (p : Row) :
    EqCoeff (lcm (gcdf xs) p) (gcdf (xs.map (fun x=>lcm x p))) := by
  intro k
  exact (MasonTotalLcmAlgebra.comm (gcdf xs) p k).trans ((join p xs k).trans
    (gcd_map_recode xs (lcm p) (fun x=>lcm x p) (MasonTotalLcmAlgebra.comm p) k))

#print axioms gcd_recode
#print axioms gcd_unit
#print axioms lcm_zero
#print axioms meet
#print axioms join
#print axioms meet_right
#print axioms join_right
end CoefficientPole.MasonFiniteDistributivity
