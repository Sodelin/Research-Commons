import MasonRepresentedLattice1700
import MasonTotalGcdMeasures1650
set_option autoImplicit false
namespace CoefficientPole.MasonLiveDistributivity
open MasonRepresentedLattice (Present row present_row gcd_coeff lcm_coeff)
open MasonCommonRosterLattice (meet join)
open MasonOuterWeights (Weights)
open MasonWeightedDivisibility (powered)
open MasonNestedPairwise (Each Pairwise)
open MasonBasisProperties (Compact)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients)
open StockPolynomialContent (content content_live)
open IntegerRowArithmetic (scale scale_coeff)
open MasonStripScale (Rel flip scaled)
open MasonSignedContentReadout (signed)

abbrev gcd := MasonTotalGcdAlgebra.gcd
abbrev lcm := MasonTotalLcmAlgebra.lcm

def alias_present {rs : List (List Int)} {A : Weights rs} {p q : List Int}
    (P : Present p A) (E : ∀ k,coefficients p k=coefficients q k) : Present q A := by
  refine ⟨?_,MasonStripRunScale.trans P.rel (MasonCompactRecode.coefficientsAlias E)⟩
  obtain ⟨k,nz⟩ := P.live
  exact ⟨k,fun z=>nz ((E k).trans z)⟩

def signed_present {rs : List (List Int)} {A : Weights rs} {p : List Int}
    (P : Live p) (E : ∀ k,coefficients p k=coefficients (scale (signed p) (powered A)) k) :
    Present p A := by
  have nz : signed p≠0 := by
    obtain ⟨k,v⟩ := P
    intro z
    have e := (E k).trans (scale_coeff _ _ _)
    rw [z,Int.zero_mul] at e
    exact v e
  exact ⟨P,MasonStripRunScale.trans (scaled nz (scale_coeff _ _))
    (MasonCompactRecode.coefficientsAlias (fun k=>(E k).symm))⟩

def gcd_present {rs : List (List Int)} (F : Each Compact rs) (C : Pairwise rs)
    {p q : List Int} {A B : Weights rs} (P : Present p A) (Q : Present q B) :
    Present (gcd p q) (meet A B) :=
  alias_present (present_row F _ _ (Nat.gcd_ne_zero_left (content_live P.live)))
    (fun k=>(gcd_coeff F C P Q k).symm)

def lcm_present {rs : List (List Int)} (F : Each Compact rs) (C : Pairwise rs)
    {p q : List Int} {A B : Weights rs} (P : Present p A) (Q : Present q B) :
    Present (lcm p q) (join A B) :=
  alias_present (present_row F _ _ (Nat.lcm_ne_zero (content_live P.live) (content_live Q.live)))
    (fun k=>(lcm_coeff F C P Q k).symm)

/-- Lifts the only remaining scalar identity to actual nested GCD/LCM
    outputs. Exponent redistribution and all exact algorithmic transport
    occur in Lean; no second common refinement is needed for nested calls. -/
theorem meet_core {rs : List (List Int)} (F : Each Compact rs) (C : Pairwise rs)
    {p q r : List Int} {A B D : Weights rs}
    (P : Present p A) (Q : Present q B) (R : Present r D)
    (H : Nat.gcd (content p) (Nat.lcm (content q) (content r)) =
      Nat.lcm (Nat.gcd (content p) (content q)) (Nat.gcd (content p) (content r))) (k : Nat) :
    coefficients (gcd p (lcm q r)) k=coefficients (lcm (gcd p q) (gcd p r)) k := by
  have X := gcd_coeff F C P (lcm_present F C Q R) k
  have Y := lcm_coeff F C (gcd_present F C P Q) (gcd_present F C P R) k
  rw [MasonTotalLcmMeasures.content_exact,H,MasonCommonRosterLattice.meet_distrib] at X
  rw [MasonTotalGcdMeasures.content_exact,MasonTotalGcdMeasures.content_exact] at Y
  exact X.trans Y.symm

theorem join_core {rs : List (List Int)} (F : Each Compact rs) (C : Pairwise rs)
    {p q r : List Int} {A B D : Weights rs}
    (P : Present p A) (Q : Present q B) (R : Present r D)
    (H : Nat.lcm (content p) (Nat.gcd (content q) (content r)) =
      Nat.gcd (Nat.lcm (content p) (content q)) (Nat.lcm (content p) (content r))) (k : Nat) :
    coefficients (lcm p (gcd q r)) k=coefficients (gcd (lcm p q) (lcm p r)) k := by
  have X := lcm_coeff F C P (gcd_present F C Q R) k
  have Y := gcd_coeff F C (lcm_present F C P Q) (lcm_present F C P R) k
  rw [MasonTotalGcdMeasures.content_exact,H,MasonCommonRosterLattice.join_distrib] at X
  rw [MasonTotalLcmMeasures.content_exact,MasonTotalLcmMeasures.content_exact] at Y
  exact X.trans Y.symm

theorem actual_meet {p q r : List Int} (P : Live p) (Q : Live q) (R : Live r)
    (H : Nat.gcd (content p) (Nat.lcm (content q) (content r)) =
      Nat.lcm (Nat.gcd (content p) (content q)) (Nat.gcd (content p) (content r))) (k : Nat) :
    coefficients (gcd p (lcm q r)) k=coefficients (lcm (gcd p q) (gcd p r)) k := by
  let A := MasonCompactDomain.verified P
  let B := MasonCompactDomain.verified Q
  let C := MasonCompactDomain.verified R
  let T := MasonTripleOverlap.actual A.2 B.2 C.2
  let S := MasonTripleOverlap.actual_exact A.2 B.2 C.2
  exact meet_core (MasonTripleOverlap.normal T.good) T.separated
    (signed_present P S.left) (signed_present Q S.mid) (signed_present R S.right) H k

theorem actual_join {p q r : List Int} (P : Live p) (Q : Live q) (R : Live r)
    (H : Nat.lcm (content p) (Nat.gcd (content q) (content r)) =
      Nat.gcd (Nat.lcm (content p) (content q)) (Nat.lcm (content p) (content r))) (k : Nat) :
    coefficients (lcm p (gcd q r)) k=coefficients (gcd (lcm p q) (lcm p r)) k := by
  let A := MasonCompactDomain.verified P
  let B := MasonCompactDomain.verified Q
  let C := MasonCompactDomain.verified R
  let T := MasonTripleOverlap.actual A.2 B.2 C.2
  let S := MasonTripleOverlap.actual_exact A.2 B.2 C.2
  exact join_core (MasonTripleOverlap.normal T.good) T.separated
    (signed_present P S.left) (signed_present Q S.mid) (signed_present R S.right) H k

#print axioms signed_present
#print axioms gcd_present
#print axioms lcm_present
#print axioms meet_core
#print axioms join_core
#print axioms actual_meet
#print axioms actual_join
end CoefficientPole.MasonLiveDistributivity
