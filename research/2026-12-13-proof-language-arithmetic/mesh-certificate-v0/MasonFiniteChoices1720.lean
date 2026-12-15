import MasonFiniteRectangle1715
set_option autoImplicit false
namespace CoefficientPole.MasonFiniteChoices
open MasonFiniteLattice (Row EqCoeff)
open MasonFiniteDistributivity (gcdf lcmf gcd_recode)
open MasonLiveDistributivity (gcd lcm)
open MasonFiniteRectangle (cross)
open ListDegree (coefficients)

/-- Extend every tail choice once per element of the current family.
    Empty families contribute no choices; duplicate rows remain positional. -/
def extend : List Row → List (List Row) → List (List Row)
  | [],_ => []
  | p::ps,T => T.map (p::·) ++ extend ps T

def choices : List (List Row) → List (List Row)
  | [] => [[]]
  | ps::P => extend ps (choices P)

private theorem map_append_exact {a b : Type} (f : a→b) (xs ys : List a) :
    (xs++ys).map f=xs.map f++ys.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (f x)) ih

private theorem map_gcd_block (p : Row) (T : List (List Row)) :
    (T.map (p::·)).map gcdf=(T.map gcdf).map (gcd p) := by
  induction T with
  | nil => rfl
  | cons v T ih => exact congrArg (List.cons (gcd p (gcdf v))) ih

private theorem map_lcm_block (p : Row) (T : List (List Row)) :
    (T.map (p::·)).map lcmf=(T.map lcmf).map (lcm p) := by
  induction T with
  | nil => rfl
  | cons v T ih => exact congrArg (List.cons (lcm p (lcmf v))) ih

theorem map_gcd_extend (xs : List Row) (T : List (List Row)) :
    (extend xs T).map gcdf=cross gcd xs (T.map gcdf) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change ((T.map (p::·))++extend ps T).map gcdf =
      (T.map gcdf).map (gcd p) ++ cross gcd ps (T.map gcdf)
    rw [map_append_exact,map_gcd_block,ih]

theorem map_lcm_extend (xs : List Row) (T : List (List Row)) :
    (extend xs T).map lcmf=cross lcm xs (T.map lcmf) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change ((T.map (p::·))++extend ps T).map lcmf =
      (T.map lcmf).map (lcm p) ++ cross lcm ps (T.map lcmf)
    rw [map_append_exact,map_lcm_block,ih]

/-- Finite choice expansion for the actual total coefficient GCD of family
    LCMs: enumerate every positional choice vector, GCD each vector, then
    LCM the resulting roster. Arbitrary empty and zero families are included. -/
theorem meet (P : List (List Row)) :
    EqCoeff (gcdf (P.map lcmf)) (lcmf ((choices P).map gcdf)) := by
  induction P with
  | nil => exact fun _=>rfl
  | cons xs P ih =>
    intro k
    have h := MasonFiniteRectangle.meet xs ((choices P).map gcdf) k
    rw [←map_gcd_extend] at h
    exact (gcd_recode (fun _=>rfl) ih k).trans h

/-- Dual finite choice expansion, LCM of family GCDs. -/
theorem join (P : List (List Row)) :
    EqCoeff (lcmf (P.map gcdf)) (gcdf ((choices P).map lcmf)) := by
  induction P with
  | nil => exact fun _=>rfl
  | cons xs P ih =>
    intro k
    have h := MasonFiniteRectangle.join xs ((choices P).map lcmf) k
    rw [←map_lcm_extend] at h
    exact (MasonTotalLcmAlgebra.recode (fun _=>rfl) ih k).trans h

theorem choices_outer_empty : choices []=[[]] := rfl

private theorem extend_tail_empty (xs : List Row) : extend xs []=[] := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

theorem choices_has_empty (P : List (List Row)) (E : ([] : List Row)∈P) :
    choices P=[] := by
  induction P with
  | nil => cases E
  | cons ps P ih =>
    cases E with
    | head => rfl
    | tail _ e =>
      change extend ps (choices P)=[]
      rw [ih e,extend_tail_empty]

theorem meet_empty_family (P : List (List Row)) (E : ([] : List Row)∈P) :
    EqCoeff (gcdf (P.map lcmf)) [1] := by
  have h := meet P
  rw [choices_has_empty P E] at h
  exact h

theorem join_empty_family (P : List (List Row)) (E : ([] : List Row)∈P) :
    EqCoeff (lcmf (P.map gcdf)) [] := by
  have h := join P
  rw [choices_has_empty P E] at h
  exact h

#print axioms map_gcd_extend
#print axioms map_lcm_extend
#print axioms meet
#print axioms join
#print axioms choices_outer_empty
#print axioms choices_has_empty
#print axioms meet_empty_family
#print axioms join_empty_family
end CoefficientPole.MasonFiniteChoices
