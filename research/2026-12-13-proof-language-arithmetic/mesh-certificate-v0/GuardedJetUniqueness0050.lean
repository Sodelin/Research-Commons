import ZeroSeamCriterion
import CancelledHoleAudit2325
set_option autoImplicit false
namespace CoefficientPole.GuardedJetUniqueness0050
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalProgram (inv)
local notation:70 a " ⊗ " b => RealLinear.mul a b

/-- The sum of indexed terms strictly below n. -/
def sumBefore : (n : Nat) → (Fin n → Value) → Value
  | 0, _ => atom 0
  | n+1, f => add (sumBefore n (fun i => f i.castSucc)) (f (Fin.last n))

theorem prefixCongr (n : Nat) (f g : Fin n → Value) (H : ∀ i, Same (f i) (g i)) :
    Same (sumBefore n f) (sumBefore n g) := by
  induction n with
  | zero => rfl
  | succ n I =>
    exact GaugeReplay.carryAdd (I _ _ (fun i => H i.castSucc)) (H (Fin.last n))

/-- The kth convolution coefficient, with the diagonal explicitly
    separated from all strictly earlier coefficients. -/
def coefficient (b c : Nat → Value) (k : Nat) : Value :=
  add (sumBefore k (fun i => b (k-i.val) ⊗ c i.val)) (b 0 ⊗ c k)

def Receipt (a b c : Nat → Value) (n : Nat) : Prop :=
  ∀ k, k<n → Same (coefficient b c k) (a k)

private theorem addCancel {x y z : Value} (H : Same (add x y) (add x z)) : Same y z :=
  same_trans (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel x y).symm
    (same_trans (GaugeReplay.carryAdd H (show Same (neg x) (neg x) from rfl)) (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel x z))

private theorem mulCancel {b x y : Value} (B : b.v≠0) (H : Same (b ⊗ x) (b ⊗ y)) : Same x y := by
  change (b.v*x.v)*(b.d*y.d)=(b.v*y.v)*(b.d*x.d) at H
  have E : (b.v*b.d)*(x.v*y.d)=(b.v*b.d)*(y.v*x.d) := calc
    _ = (b.v*x.v)*(b.d*y.d) := by ac_rfl
    _ = (b.v*y.v)*(b.d*x.d) := H
    _ = _ := by ac_rfl
  exact Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero B (Int.ne_of_gt b.pos)) E

/-- Uniqueness is finite, relative to the rational value relation and
    just the nonzero leading denominator. No convergence premise. -/
theorem unique (a b c d : Nat → Value) (n : Nat) (B : (b 0).v≠0)
    (C : Receipt a b c n) (D : Receipt a b d n) :
    ∀ k, k<n → Same (c k) (d k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k I =>
    intro K
    have H := prefixCongr k (fun i => b (k-i.val) ⊗ c i.val)
      (fun i => b (k-i.val) ⊗ d i.val) (fun i =>
        CubicTiltFTC.prod (show Same (b (k-i.val)) (b (k-i.val)) from rfl)
          (I i.val i.isLt (Nat.lt_trans i.isLt K)))
    have E := same_trans (C k K) (D k K).symm
    exact mulCancel B (addCancel (same_trans (GaugeReplay.carryAdd H.symm rfl) E))

/-- The same proof compares equivalent rational representations of
    both the numerator and denominator stocks. -/
theorem representationIndependent (a a' b b' c d : Nat → Value) (n : Nat)
    (B : (b 0).v≠0) (A : ∀ k, k<n → Same (a k) (a' k))
    (S : ∀ k, k<n → Same (b k) (b' k))
    (C : Receipt a b c n) (D : Receipt a' b' d n) : ∀ k, k<n → Same (c k) (d k) := by
  apply unique a b c d n B C
  intro k K
  have H := prefixCongr k (fun i => b (k-i.val) ⊗ d i.val)
    (fun i => b' (k-i.val) ⊗ d i.val)
    (fun i => CubicTiltFTC.prod (S _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) K)) rfl)
  exact same_trans (GaugeReplay.carryAdd H (CubicTiltFTC.prod
    (S 0 (Nat.lt_of_le_of_lt (Nat.zero_le k) K)) rfl))
    (same_trans (D k K) (A k K).symm)

#print axioms unique
#print axioms representationIndependent
end CoefficientPole.GuardedJetUniqueness0050
