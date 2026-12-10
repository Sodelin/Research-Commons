import Lean

namespace WindingEight
/-- Arithmetic only: all hypotheses are supplied by the geometric hand reduction. -/
theorem excessNineHistograms (a t z o d C : Nat)
    (hs : a+t+z+o+d=9) (hc : 7≤C) (ha : C≤2*a) (ht : C≤2*t) :
    (C=7 ∨ C=8) ∧
    ((a,t,z,o,d)=(4,4,0,0,1) ∨
     (a,t,z,o,d)=(4,4,0,1,0) ∨
     (a,t,z,o,d)=(4,4,1,0,0) ∨
     (a,t,z,o,d)=(4,5,0,0,0) ∨
     (a,t,z,o,d)=(5,4,0,0,0)) := by
  have h : (a=4 ∧ t=4 ∧ z=0 ∧ o=0 ∧ d=1) ∨
           (a=4 ∧ t=4 ∧ z=0 ∧ o=1 ∧ d=0) ∨
           (a=4 ∧ t=4 ∧ z=1 ∧ o=0 ∧ d=0) ∨
           (a=4 ∧ t=5 ∧ z=0 ∧ o=0 ∧ d=0) ∨
           (a=5 ∧ t=4 ∧ z=0 ∧ o=0 ∧ d=0) := by omega
  constructor
  · omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide

theorem upperAssembly (D : Nat) : D+3*(2*D+3)+(D+2)=8*D+11 := by omega

#print axioms excessNineHistograms
#print axioms upperAssembly
end WindingEight

namespace RadialTail
theorem weightedTail {a b m k n : Nat} (hab : a ≤ b) (hb : 0 < b)
    (h : m * a ^ n < k * b ^ n) (j : Nat) :
    m * a ^ (n+j) < k * b ^ (n+j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hab) (Nat.mul_lt_mul_of_pos_right ih hb)

/-- Majorant comparison only; the site bounds and finite moment table are separate. -/
theorem certified (j : Nat) :
    20801934553136801926 * 46085 ^ (222+j) <
    536747396440333460 * 46853 ^ (222+j) := by
  apply weightedTail <;> decide +kernel
#print axioms certified
end RadialTail
