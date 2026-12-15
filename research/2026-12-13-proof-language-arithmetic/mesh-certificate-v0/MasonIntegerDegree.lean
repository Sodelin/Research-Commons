import MasonIntegerCoefficients
set_option autoImplicit false
namespace CoefficientPole.IntegerDegree
open IntegerHost (rules laws)
open OrdinaryProduct (derivative zero_index)
open SignedOrderCore (switch slide)

def Bound (p : Series Int) (n : Nat) : Prop := ∀ k, n<k → p k=0
def Degree (p : Series Int) (n : Nat) : Prop := Bound p n ∧ p n≠0

theorem weight_nonzero (k : Nat) {x : Int} (nz : x≠0) :
    Int.ofNat (k+1)*x≠0 := by
  intro h
  have b : rules.wt 0 x = 0 := zero_index laws x
  have q : rules.eq (rules.wt (k+1) x) (rules.wt 0 x) := h.trans b.symm
  have e := rules.faithful nz q
  exact Nat.not_succ_le_zero k (Nat.le_of_eq e)

theorem derivative_coeff_zero (p : Series Int) (k : Nat) :
    derivative rules p k=0 ↔ p (k+1)=0 := by
  change Int.ofNat (k+1)*p (k+1)=0 ↔ p (k+1)=0
  constructor
  · intro h
    by_cases b : p (k+1)=0
    · exact b
    · exact False.elim (weight_nonzero k b h)
  · intro h
    rw [h,Int.mul_zero]

theorem bound_step (p : Series Int) (n : Nat) :
    Bound (derivative rules p) n ↔ Bound p (n+1) := by
  constructor
  · intro h k hi
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ k => exact (derivative_coeff_zero p k).mp (h k (Nat.lt_of_succ_lt_succ hi))
  · intro h k hi
    exact (derivative_coeff_zero p k).mpr (h (k+1) (Nat.succ_lt_succ hi))

theorem degree_step (p : Series Int) (n : Nat) :
    Degree (derivative rules p) n ↔ Degree p (n+1) :=
  ⟨fun h=>⟨(bound_step p n).mp h.1,fun z=>h.2 ((derivative_coeff_zero p n).mpr z)⟩,
    fun h=>⟨(bound_step p n).mpr h.1,fun z=>h.2 ((derivative_coeff_zero p n).mp z)⟩⟩

def iterDerivative (p : Series Int) : Nat→Series Int
  | 0 => p
  | k+1 => iterDerivative (derivative rules p) k

theorem iter_degree (p : Series Int) (n k : Nat) :
    Degree (iterDerivative p k) n ↔ Degree p (n+k) := by
  induction k generalizing p with
  | zero => exact Iff.rfl
  | succ k ih => exact (ih (derivative rules p)).trans (degree_step p (n+k))

theorem iter_bound (p : Series Int) (n k : Nat) :
    Bound (iterDerivative p k) n ↔ Bound p (n+k) := by
  induction k generalizing p with
  | zero => exact Iff.rfl
  | succ k ih => exact (ih (derivative rules p)).trans (bound_step p (n+k))

theorem after_degree (p : Series Int) (n : Nat) (h : Bound p n) (a : Nat) :
    iterDerivative p (n+1) a=0 := by
  induction n generalizing p with
  | zero => exact (derivative_coeff_zero p a).mpr (h (a+1) (Nat.zero_lt_succ _))
  | succ n ih => exact ih (derivative rules p) ((bound_step p n).mpr h)

def falling (n : Nat) : Nat→Int
  | 0 => 1
  | k+1 => Int.ofNat (n+k+1)*falling n k

theorem iter_coefficient (p : Series Int) (n k : Nat) :
    iterDerivative p k n=falling n k*p (n+k) := by
  induction k generalizing p with
  | zero => exact (Int.one_mul _).symm
  | succ k ih =>
    change iterDerivative (derivative rules p) k n=_
    rw [ih]
    change falling n k*(Int.ofNat (n+k+1)*p (n+k+1))=
      (Int.ofNat (n+k+1)*falling n k)*p (n+k+1)
    exact (switch _ _ _).trans (slide _ _ _).symm

theorem degree_zero_exact (p : Series Int) (n : Nat) (h : Degree p n) :
    (iterDerivative p n 0=falling 0 n*p n) ∧ iterDerivative p n 0≠0 ∧
      ∀ a, iterDerivative p (n+1) a=0 := by
  have e : n=0+n := (Nat.zero_add n).symm
  exact ⟨(iter_coefficient p 0 n).trans (congrArg (fun k=>falling 0 n*p k) e.symm),
    ((iter_degree p 0 n).mpr (e ▸ h)).2, after_degree p n h.1⟩

#print axioms derivative_coeff_zero
#print axioms degree_step
#print axioms iter_degree
#print axioms iter_coefficient
#print axioms degree_zero_exact
end CoefficientPole.IntegerDegree

