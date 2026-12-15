import MasonCenteredRootSurvival1210
set_option autoImplicit false
namespace CoefficientPole.CenteredTruncation
open IntegerCenter ListDegree
open IntegerDegree (Bound)
open PairArithmetic

private theorem centered_zero (s : Int) (p : List Int) (h : ∀ n, coefficients p n=0)
    (n : Nat) : coefficients (recenter s p) n=0 := by
  induction p generalizing n with
  | nil => rfl
  | cons a t ih =>
    have e : a=0 := h 0
    have z := ih (fun k=>h (k+1))
    change coefficients (IntegerSynthetic.rebuild (-s) a (recenter s t)) n = 0
    cases n with
    | zero => rw [head_rebuild,e,z,Int.mul_zero,diag]
    | succ n => rw [tail_rebuild,z,z,Int.mul_zero,diag]

theorem center_congruence (s : Int) (p q : List Int)
    (h : ∀ n,coefficients p n=coefficients q n) (n : Nat) :
    coefficients (recenter s p) n=coefficients (recenter s q) n := by
  induction p generalizing q n with
  | nil => exact (centered_zero s q (fun k=>(h k).symm) n).symm
  | cons a t ih =>
    cases q with
    | nil => exact centered_zero s (a::t) h n
    | cons b u =>
      have e : a=b := h 0
      have z := ih u (fun k=>h (k+1))
      change coefficients (IntegerSynthetic.rebuild (-s) a (recenter s t)) n =
        coefficients (IntegerSynthetic.rebuild (-s) b (recenter s u)) n
      cases n with
      | zero => rw [head_rebuild,head_rebuild,e,z]
      | succ n => rw [tail_rebuild,tail_rebuild,z n,z (n+1)]

private theorem take_congr (p : List Int) (k : Nat)
    (z : ∀ j, k≤j → coefficients p j=0) (j : Nat) :
    coefficients (p.take k) j=coefficients p j := by
  induction k generalizing p j with
  | zero => exact (z j (Nat.zero_le _)).symm
  | succ k ih =>
    cases p with
    | nil => rfl
    | cons a t =>
      cases j with
      | zero => rfl
      | succ j => exact ih t (fun i h=>z (i+1) (Nat.succ_le_succ h)) j

theorem center_supported_prefix (s : Int) (p : List Int) (d : Nat)
    (cap : Bound (coefficients p) d) (n : Nat) :
    coefficients (recenter s (p.take (d+1))) n=coefficients (recenter s p) n :=
  center_congruence s (p.take (d+1)) p (take_congr p (d+1) cap) n

#print axioms centered_zero
#print axioms center_congruence
#print axioms center_supported_prefix
end CoefficientPole.CenteredTruncation
