import Lean
namespace ProofBridge.DyadicInterpolation
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

def oddProduct : Nat → Nat
  | 0 => 1
  | n+1 => (2^(n+1)-1) * oddProduct n

def lowerGaps (o : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (2^(o+n+1)-2^o) * lowerGaps (o+1) n

def upperGaps (o : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (2^(o+n+1)-2^o) * upperGaps o n

theorem gapFactor (o n : Nat) : 2^(o+n)-2^o = 2^o*(2^n-1) := by
  rw [Nat.pow_add, Nat.mul_sub, Nat.mul_one]

theorem lowerProduct (o n : Nat) :
    lowerGaps o n = 2^(o*n+tri n) * oddProduct n := by
  induction n generalizing o with
  | zero => simp [lowerGaps, tri, oddProduct]
  | succ n ih =>
    simp only [lowerGaps, ih, tri, oddProduct]
    rw [show o+n+1=o+(n+1) by omega, gapFactor]
    have hExp : o*(n+1)+(tri n+n) = o+((o+1)*n+tri n) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    rw [hExp, Nat.pow_add 2 o ((o+1)*n+tri n)]
    ac_rfl

theorem upperProduct (o n : Nat) : upperGaps o n = 2^(o*n)*oddProduct n := by
  induction n with
  | zero => simp [upperGaps, oddProduct]
  | succ n ih =>
    simp only [upperGaps, ih, oddProduct]
    rw [show o+n+1=o+(n+1) by omega, gapFactor]
    rw [show o*(n+1)=o*n+o by rw [Nat.mul_add, Nat.mul_one]]
    rw [Nat.pow_add 2 (o*n) o]
    ac_rfl

theorem pairedProduct (i j : Nat) :
    lowerGaps 0 i * upperGaps i j = 2^(tri i+i*j) * (oddProduct i*oddProduct j) := by
  rw [lowerProduct, upperProduct, Nat.zero_mul, Nat.zero_add, Nat.pow_add]
  ac_rfl

theorem triangularComplement (i j : Nat) :
    tri (i+j) = tri i+tri j+i*j := by
  induction j with
  | zero => simp [tri]
  | succ j ih =>
    rw [Nat.add_succ, tri, tri, ih, Nat.mul_add, Nat.mul_one]
    omega

theorem cumulativeExponent (i j : Nat) : tri i+i*j = tri (i+j)-tri j := by
  rw [triangularComplement]
  omega
end ProofBridge.DyadicInterpolation
#print axioms ProofBridge.DyadicInterpolation.pairedProduct
#print axioms ProofBridge.DyadicInterpolation.cumulativeExponent
namespace ProofBridge.DyadicInterpolation
theorem twiceTri (n : Nat) : 2*tri n+n=n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, Nat.mul_add]
    have h : (n+1)*(n+1)=n*n+n+n+1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [h]
    omega

theorem integerToDyadicExponent (i j : Nat) :
    (i+j)*(i+j) = (tri i+i*j) + (tri i+i+tri j+j) + (tri j+i*j) := by
  have h₁ := twiceTri i
  have h₂ := twiceTri j
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm j i]
  omega
end ProofBridge.DyadicInterpolation
#print axioms ProofBridge.DyadicInterpolation.integerToDyadicExponent