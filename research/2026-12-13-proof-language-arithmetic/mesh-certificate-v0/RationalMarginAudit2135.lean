import Lean
import Std

namespace RationalMarginAudit2135

theorem even_of_sq_even (k : Nat) (h : k*k % 2 = 0) : k % 2 = 0 := by
  rw [Nat.mul_mod] at h
  by_cases n : k % 2 = 0
  · exact n
  have hr : k % 2 = 1 := by omega
  simp [hr] at h

theorem mul_double_square (k : Nat) : (2*k)*(2*k) = 4*(k*k) := by
  calc
    (2*k)*(2*k) = (2*2)*(k*k) := by ac_rfl
    _ = _ := rfl

theorem irrational (q : Nat) : ∀ p : Nat, 0 < q → 2*(p*p) ≠ q*q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro p hq h
    have eq0 : q*q % 2 = 0 := by rw [← h]; omega
    have evq := even_of_sq_even q eq0
    let k := q/2
    have qk : q = 2*k := by dsimp [k]; omega
    rw [qk, mul_double_square] at h
    have hp : p*p = 2*(k*k) := by omega
    have ep0 : p*p % 2 = 0 := by rw [hp]; omega
    have evp := even_of_sq_even p ep0
    let l := p/2
    have pl : p = 2*l := by dsimp [l]; omega
    rw [pl, mul_double_square] at hp
    have hk : 0 < k := by omega
    have hlt : k < q := by omega
    exact ih k hlt l hk (by omega)

theorem scale_mul (a b x y : Nat) : (a*x)*(b*y) = (a*b)*(x*y) := by ac_rfl

theorem pellStep (p q : Nat) (H : q*q = 2*(p*p)+1) :
    (4*p+3*q)*(4*p+3*q) = 2*((3*p+2*q)*(3*p+2*q))+1 := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [scale_mul 4 4 p p, scale_mul 3 4 q p, scale_mul 4 3 p q, scale_mul 3 3 q q,
    scale_mul 3 3 p p, scale_mul 2 3 q p, scale_mul 3 2 p q, scale_mul 2 2 q q]
  rw [Nat.mul_comm q p]
  omega

theorem pellUnbounded (n : Nat) : ∃ p q : Nat, p ≤ q ∧ n < q ∧ q*q = 2*(p*p)+1 := by
  induction n with
  | zero => exact ⟨0, 1, by decide, by decide, rfl⟩
  | succ n ih =>
    obtain ⟨p,q,L,M,H⟩ := ih
    exact ⟨3*p+2*q, 4*p+3*q, by omega, by omega, pellStep p q H⟩

def sqResidual (p q : Nat) : Nat :=
  let a := 2*(p*p)
  let b := q*q
  (a-b)*(a-b)+(b-a)*(b-a)

theorem strict_on_rational (p q : Nat) (Q : 0 < q) : 0 < sqResidual p q := by
  let a := 2*(p*p)
  let b := q*q
  change 0 < (a-b)*(a-b)+(b-a)*(b-a)
  have U : a ≠ b := irrational q p Q
  have h : a < b ∨ b < a := by omega
  rcases h with h | h
  · have P : 0 < b-a := by omega
    exact Nat.lt_of_lt_of_le (Nat.mul_pos P P) (Nat.le_add_left _ _)
  · have P : 0 < a-b := by omega
    exact Nat.lt_of_lt_of_le (Nat.mul_pos P P) (Nat.le_add_right _ _)

theorem no_uniform_rational_margin (A B : Nat) (HA : 0 < A) :
    ∃ p q : Nat, p ≤ q ∧ 0 < q ∧ B * sqResidual p q < A * ((q*q)*(q*q)) := by
  obtain ⟨p,q,L,M,H⟩ := pellUnbounded B
  have Q : 0 < q := by omega
  have POL : sqResidual p q = 1 := by
    dsimp [sqResidual]
    have e1 : 2*(p*p)-q*q = 0 := by omega
    have e2 : q*q-2*(p*p) = 1 := by omega
    rw [e1, e2]
  have q2 : q ≤ q*q := by
    simpa using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
  have q4 : q*q ≤ (q*q)*(q*q) := by
    simpa using Nat.mul_le_mul_left (q*q) (show 1 ≤ q*q by omega)
  have Aq4 : (q*q)*(q*q) ≤ A*((q*q)*(q*q)) := by
    simpa using Nat.mul_le_mul_right ((q*q)*(q*q)) (show 1 ≤ A by omega)
  exact ⟨p,q,L,Q,by simpa [POL] using (Nat.lt_of_lt_of_le M (Nat.le_trans q2 (Nat.le_trans q4 Aq4)))⟩

#print axioms strict_on_rational
#print axioms no_uniform_rational_margin
end RationalMarginAudit2135
