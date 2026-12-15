import MasonRosterTrace1410
import MasonRosterRemoved1410
set_option autoImplicit false
namespace CoefficientPole.MasonMultiplicityLaw
open StockPowerInventory (Roster)
open StockRosterPeel (peel)
open StockDerivativeStrip (Trace snapshots)
open StockRosterTrace (Aligned)
open MasonRosterDegrees (degreeScan base_live read)

def factorDegree (f : List Int) (F : StockPolynomialPacking.Bezout f (ListDegree.diffList f)) : Nat :=
  (degreeScan f (base_live F)).1

/-- At depth j each original certified exponent e contributes (e-j)*degree(f).
    Subtraction is Nat subtraction, so expired slots give zero credit. -/
def weight (j : Nat) {p g r h : List Int} (T : Roster p g r h) : Nat :=
  match T with
  | .nil => 0
  | .cons f n F _ tail => factorDegree f F*(n+1-j)+weight j tail

theorem weight_zero {p g r h : List Int} (T : Roster p g r h) :
    weight 0 T = (read T).original := by
  induction T with
  | nil => rfl
  | cons f n F C tail ih =>
    change factorDegree f F*(n+1-0)+weight 0 tail =
      factorDegree f F*(n+1)+(read tail).original
    rw [Nat.sub_zero,ih]

theorem weight_peel {p g r h : List Int} (T : Roster p g r h) (j : Nat) :
    weight j (peel T).roster = weight (j+1) T := by
  induction T with
  | nil => rfl
  | cons f n F C tail ih =>
    cases n with
    | zero =>
      change weight j (peel tail).roster = factorDegree f F*(1-(j+1))+weight (j+1) tail
      rw [Nat.succ_sub_succ_eq_sub,Nat.zero_sub,Nat.mul_zero,Nat.zero_add]
      exact ih
    | succ n =>
      change factorDegree f F*(n+1-j)+weight j (peel tail).roster =
        factorDegree f F*((n+1)+1-(j+1))+weight (j+1) tail
      rw [Nat.succ_sub_succ_eq_sub,ih]

def profile (fuel depth : Nat) {p g r h : List Int} (T : Roster p g r h) : List Nat :=
  match fuel with
  | 0 => [weight depth T]
  | n+1 => weight depth T :: profile n (depth+1) T

theorem profile_peel (fuel depth : Nat) {p g r h : List Int} (T : Roster p g r h) :
    profile fuel depth (peel T).roster = profile fuel (depth+1) T := by
  induction fuel generalizing depth with
  | zero => exact congrArg (fun j=>[j]) (weight_peel T depth)
  | succ n ih =>
    change weight depth (peel T).roster :: profile n (depth+1) (peel T).roster =
      weight (depth+1) T :: profile n ((depth+1)+1) T
    rw [weight_peel,ih]

theorem actual_profile {p z a b c f : List Int} {n len : Nat}
    {U : Trace p n z len} {T : Roster a b c f} (E : Aligned U T) :
    snapshots U = profile len 0 T := by
  induction E with
  | @stop p a b c f D T row =>
    exact congrArg (fun j=>[j])
      ((MasonStripScale.same_degree row D (read T).original_exact).trans (weight_zero T).symm)
  | @hop p z a b c f d j h D C lt U T row rest ih =>
    change (d+1)::snapshots U = weight 0 T :: profile h (0+1) T
    rw [ih,profile_peel,
      (MasonStripScale.same_degree row D (read T).original_exact).trans (weight_zero T).symm]

theorem at_depth (fuel depth k : Nat) {p g r h : List Int} (T : Roster p g r h)
    (hk : k≤fuel) : (profile fuel depth T)[k]? = some (weight (depth+k) T) := by
  induction fuel generalizing k depth with
  | zero =>
    have e := Nat.eq_zero_of_le_zero hk
    subst k
    change some (weight depth T)=some (weight (depth+0) T)
    rw [Nat.add_zero]
  | succ fuel ih =>
    cases k with
    | zero =>
      change some (weight depth T)=some (weight (depth+0) T)
      rw [Nat.add_zero]
    | succ k =>
      change (profile fuel (depth+1) T)[k]?=some (weight (depth+(k+1)) T)
      rw [ih (depth+1) k (Nat.le_of_succ_le_succ hk),Nat.succ_add,Nat.add_succ]

theorem actual_depth {p z a b c f : List Int} {n len : Nat}
    {U : Trace p n z len} {T : Roster a b c f} (E : Aligned U T)
    {k : Nat} (hk : k≤len) : (snapshots U)[k]? = some (weight k T) := by
  rw [actual_profile E,at_depth len 0 k T hk,Nat.zero_add]

#print axioms weight_zero
#print axioms weight_peel
#print axioms actual_profile
#print axioms actual_depth
end CoefficientPole.MasonMultiplicityLaw
