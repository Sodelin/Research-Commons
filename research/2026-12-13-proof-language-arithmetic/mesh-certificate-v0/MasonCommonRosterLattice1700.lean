import MasonIntegralLcmAgreement1650
import MasonTotalAbsorption1655
set_option autoImplicit false
namespace CoefficientPole.MasonCommonRosterLattice
open MasonOuterWeights (Weights view entries)
open MasonOverlapMeetJoin (Exponents relabel)
open MasonOverlapSideViews (L R)
open MasonOverlapExcess (leftEx rightEx)
open MasonWeightedDivisibility (powered Le)
open StockPolynomialPacking (Divides)
open MasonNestedPairwise (Each Pairwise)
open MasonBasisProperties (Compact)
open MasonGaussSigned (PosLead one multiply powerLead)
open ListDegree (coefficients)
open StockPolynomialContent (content)
open IntegerPseudoEuclid (Live)

def zip {rs : List (List Int)} : Weights rs → Weights rs → Exponents rs
  | .nil,.nil => .nil
  | .cons m A,.cons n B => .cons m n (zip A B)

abbrev meet {rs : List (List Int)} (A B : Weights rs) :=
  MasonOverlapMeetJoin.meet (zip A B)

abbrev join {rs : List (List Int)} (A B : Weights rs) :=
  MasonOverlapMeetJoin.join (zip A B)

theorem zip_left {rs : List (List Int)} (A B : Weights rs) : relabel L (zip A B)=A := by
  induction A with
  | nil => cases B; rfl
  | cons n A ih =>
    cases B with
    | cons m B => exact congrArg (Weights.cons n) (ih B)

theorem zip_right {rs : List (List Int)} (A B : Weights rs) : relabel R (zip A B)=B := by
  induction A with
  | nil => cases B; rfl
  | cons n A ih =>
    cases B with
    | cons m B => exact congrArg (Weights.cons m) (ih B)

def shares {rs : List (List Int)} (C : Pairwise rs) (A B : Weights rs) :
    MasonCanonicalGcd.Shares (powered (meet A B)) (powered (join A B)) (powered A) (powered B) := by
  let Z := zip A B
  refine ⟨powered (relabel leftEx Z),powered (relabel rightEx Z),
    MasonOverlapExcess.excessCoprime Z C,?_,?_,MasonOverlapExcess.joinFactor Z⟩
  · intro x
    exact (congrArg (fun W=>view W x) (zip_left A B).symm).trans (MasonOverlapExcess.leftFactor Z x)
  · intro x
    exact (congrArg (fun W=>view W x) (zip_right A B).symm).trans (MasonOverlapExcess.rightFactor Z x)

def weightedLead {rs : List (List Int)} :
    (W : Weights rs) → Each Compact rs → PosLead (powered W)
  | .nil,.nil => one
  | .cons e T,.cons A B => multiply (powerLead ⟨A.degree,A.exact,A.lead⟩ e) (weightedLead T B)

def roster_entries {rs : List (List Int)} (W : Weights rs) (T : Each Compact rs) :
    Each Compact ((entries W).map Prod.snd) := (MasonOuterWeights.rows_exact W).symm ▸ T

theorem primitive {rs : List (List Int)} (W : Weights rs) (T : Each Compact rs) :
    content (powered W)=1 :=
  MasonIntegralCanonicalGcd.taggedPrimitive _ (roster_entries W T)

def greatest {rs : List (List Int)} (C : Pairwise rs) (A B : Weights rs)
    {d : List Int} (P : Divides d (powered A)) (Q : Divides d (powered B)) :
    Divides d (powered (meet A B)) :=
  (shares C A B).greatest P Q

def least {rs : List (List Int)} (T : Each Compact rs) (C : Pairwise rs) (A B : Weights rs)
    {m : List Int} (P : Divides (powered A) m) (Q : Divides (powered B) m) :
    Divides (powered (join A B)) m :=
  MasonCanonicalLcm.least_from_shares (shares C A B) (weightedLead (meet A B) T).deg P Q

theorem bounds {rs : List (List Int)} (A B : Weights rs) :
    Le (meet A B) A ∧ Le (meet A B) B ∧ Le A (join A B) ∧ Le B (join A B) := by
  induction A with
  | nil => cases B; exact ⟨.nil,.nil,.nil,.nil⟩
  | cons m A ih =>
    cases B with
    | cons n B =>
      have h := ih B
      exact ⟨.cons (Nat.min_le_left _ _) h.1,.cons (Nat.min_le_right _ _) h.2.1,
        .cons (Nat.le_max_left _ _) h.2.2.1,.cons (Nat.le_max_right _ _) h.2.2.2⟩

theorem meet_distrib {rs : List (List Int)} (A B C : Weights rs) :
    meet A (join B C)=join (meet A B) (meet A C) := by
  induction A with
  | nil => cases B; cases C; rfl
  | cons a A ih =>
    cases B with
    | cons b B =>
      cases C with
      | cons c C =>
        change Weights.cons (min a (max b c)) (meet A (join B C)) =
          Weights.cons (max (min a b) (min a c)) (join (meet A B) (meet A C))
        rw [Nat.min_max_distrib_left,ih B C]

theorem join_distrib {rs : List (List Int)} (A B C : Weights rs) :
    join A (meet B C)=meet (join A B) (join A C) := by
  induction A with
  | nil => cases B; cases C; rfl
  | cons a A ih =>
    cases B with
    | cons b B =>
      cases C with
      | cons c C =>
        change Weights.cons (max a (min b c)) (join A (meet B C)) =
          Weights.cons (min (max a b) (max a c)) (meet (join A B) (join A C))
        rw [Nat.max_min_distrib_left,ih B C]

#print axioms shares
#print axioms primitive
#print axioms greatest
#print axioms least
#print axioms bounds
#print axioms meet_distrib
#print axioms join_distrib
end CoefficientPole.MasonCommonRosterLattice
