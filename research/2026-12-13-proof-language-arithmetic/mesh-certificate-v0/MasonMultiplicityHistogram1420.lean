import MasonMultiplicityLaw1415
import MasonStripRunScale1405
set_option autoImplicit false
namespace CoefficientPole.MasonMultiplicityHistogram
open StockPowerInventory (Roster)
open StockRosterPeel (peel)
open StockDerivativeStrip (Trace removedRows)
open StockRosterTrace (Aligned)
open StockRosterRemoved (Outputs peeledRadicals all_removed)
open MasonMultiplicityLaw (factorDegree)
open MasonRosterDegrees (read)
open ListDegree (lastDegree last_exact)

def active (j : Nat) {p g r h : List Int} (T : Roster p g r h) : Nat :=
  match T with
  | .nil => 0
  | .cons f n F _ tail => (if j<n+1 then factorDegree f F else 0)+active j tail

def histogram (e : Nat) {p g r h : List Int} (T : Roster p g r h) : Nat :=
  match T with
  | .nil => 0
  | .cons f n F _ tail => (if e=n+1 then factorDegree f F else 0)+histogram e tail

theorem active_zero {p g r h : List Int} (T : Roster p g r h) :
    active 0 T = (read T).reduced := by
  induction T with
  | nil => rfl
  | cons f n F C tail ih =>
    change (if 0<n+1 then factorDegree f F else 0)+active 0 tail =
      factorDegree f F+(read tail).reduced
    rw [if_pos (Nat.zero_lt_succ _),ih]

theorem active_peel {p g r h : List Int} (T : Roster p g r h) (j : Nat) :
    active j (peel T).roster = active (j+1) T := by
  induction T with
  | nil => rfl
  | cons f n F C tail ih =>
    cases n with
    | zero =>
      change active j (peel tail).roster =
        (if j+1<0+1 then factorDegree f F else 0)+active (j+1) tail
      rw [if_neg (fun pos=>Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ pos)),Nat.zero_add]
      exact ih
    | succ n =>
      change (if j < n+1 then factorDegree f F else 0)+active j (peel tail).roster =
        (if j+1 < (n+1)+1 then factorDegree f F else 0)+active (j+1) tail
      rw [ih]
      by_cases lt : j<n+1
      · rw [if_pos lt,if_pos (Nat.succ_lt_succ lt)]
      · rw [if_neg lt,if_neg (fun h=>lt (Nat.lt_of_succ_lt_succ h))]

def activeProfile (len j : Nat) {p g r h : List Int} (T : Roster p g r h) : List Nat :=
  match len with
  | 0 => []
  | n+1 => active j T :: activeProfile n (j+1) T

private theorem shifted (len j : Nat) {p g r h : List Int} (T : Roster p g r h) :
    activeProfile len j (peel T).roster = activeProfile len (j+1) T := by
  induction len generalizing j with
  | zero => rfl
  | succ n ih =>
    change active j (peel T).roster :: activeProfile n (j+1) (peel T).roster =
      active (j+1) T :: activeProfile n ((j+1)+1) T
    rw [active_peel,ih]

private theorem map_outputs {x y : List (List Int)} (R : Outputs x y) :
    x.map lastDegree=y.map lastDegree := by
  induction R with
  | nil => rfl
  | cons e prior ih =>
    change lastDegree _ :: List.map lastDegree _ = lastDegree _ :: List.map lastDegree _
    rw [MasonStripRunScale.source_scan e,ih]

private theorem radical_profile (len : Nat) {p g r h : List Int} (T : Roster p g r h) :
    (peeledRadicals len T).map lastDegree = (activeProfile len 0 T).map some := by
  induction len generalizing p g r h with
  | zero => rfl
  | succ n ih =>
    change lastDegree r :: (peeledRadicals n (peel T).roster).map lastDegree =
      some (active 0 T) :: (activeProfile n 1 T).map some
    rw [ih (peel T).roster,shifted n 0,active_zero]
    exact congrArg (· :: (activeProfile n 1 T).map some) ((last_exact _ _).mpr (read T).reduced_exact)

theorem actual_emitted {p z a b c f : List Int} {n len : Nat}
    {U : Trace p n z len} {T : Roster a b c f} (E : Aligned U T) :
    (removedRows U).map lastDegree = (activeProfile len 0 T).map some :=
  (map_outputs (all_removed E)).trans (radical_profile len T)

theorem active_split {p g r h : List Int} (T : Roster p g r h) (j : Nat) :
    active j T = histogram (j+1) T + active (j+1) T := by
  induction T with
  | nil => rfl
  | cons f n F C tail ih =>
    have classify : (if j<n+1 then factorDegree f F else 0) =
        (if j+1=n+1 then factorDegree f F else 0)+(if j+1<n+1 then factorDegree f F else 0) := by
      by_cases eq : j+1=n+1
      · have lt : j < n+1 := eq ▸ Nat.lt_succ_self j
        have no : ¬ j+1<n+1 := fun h=>Nat.lt_irrefl _ (eq ▸ h)
        rw [if_pos lt,if_pos eq,if_neg no,Nat.add_zero]
      · by_cases lt : j+1<n+1
        · rw [if_pos (Nat.lt_trans (Nat.lt_succ_self _) lt),if_neg eq,if_pos lt,Nat.zero_add]
        · have no : ¬ j<n+1 := fun h=>eq (Nat.le_antisymm (Nat.succ_le_of_lt h) (Nat.le_of_not_lt lt))
          rw [if_neg no,if_neg eq,if_neg lt]
    change (if j<n+1 then factorDegree f F else 0)+active j tail =
      ((if j+1=n+1 then factorDegree f F else 0)+histogram (j+1) tail) +
      ((if j+1<n+1 then factorDegree f F else 0)+active (j+1) tail)
    rw [classify,ih,Nat.add_assoc,Nat.add_assoc,←Nat.add_assoc
      (if j+1<n+1 then factorDegree f F else 0) (histogram (j+1) tail),
      Nat.add_comm (if j+1<n+1 then factorDegree f F else 0) (histogram (j+1) tail),
      Nat.add_assoc]

theorem histogram_diff {p g r h : List Int} (T : Roster p g r h) (j : Nat) :
    active j T-active (j+1) T = histogram (j+1) T := by
  rw [active_split T j,Nat.add_comm]
  exact cancel (active (j+1) T) (histogram (j+1) T)
where
  cancel (a b : Nat) : a+b-a=b := by
    induction a with
    | zero => exact Nat.zero_add _
    | succ a ih => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub,ih]

#print axioms active_zero
#print axioms active_peel
#print axioms actual_emitted
#print axioms active_split
#print axioms histogram_diff
end CoefficientPole.MasonMultiplicityHistogram
