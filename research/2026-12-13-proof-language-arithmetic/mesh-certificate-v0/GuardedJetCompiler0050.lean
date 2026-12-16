import GuardedJetUniqueness0050
set_option autoImplicit false
namespace CoefficientPole.GuardedJetCompiler0050
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalProgram (inv)
local notation:70 a " ⊗ " b => RealLinear.mul a b

open GuardedJetUniqueness0050 (sumBefore Receipt)
/-- Computes every coefficient using only finitely many lower indices. -/
def compile (a b : Nat → Value) (k : Nat) : Value :=
  add (a k) (neg (sumBefore k (fun i => b (k-i.val) ⊗ compile a b i.val))) ⊗ inv (b 0)
termination_by k
decreasing_by exact i.isLt

theorem compilerReceipt (a b : Nat → Value) (n : Nat) (B : (b 0).v≠0) :
    Receipt a b (compile a b) n := by
  intro k _
  let s := sumBefore k (fun i => b (k-i.val) ⊗ compile a b i.val)
  let e := add (a k) (neg s)
  change Same (add s (b 0 ⊗ compile a b k)) (a k)
  have E : compile a b k = e ⊗ inv (b 0) := by
    exact compile.eq_1 a b k
  rw [E]
  have H : Same (b 0 ⊗ (e ⊗ inv (b 0))) ((b 0 ⊗ e) ⊗ inv (b 0)) := by
    unfold Same RealLinear.mul
    dsimp only
    ac_rfl
  have N : Same (add s e) (a k) := by
    have D : Same (add s (add (a k) (neg s))) (add (add s (a k)) (neg s)) := by
      simp [Same,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.add_assoc,
        Int.add_comm,Int.add_left_comm,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    exact same_trans D (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel s (a k))
  exact same_trans (GaugeReplay.carryAdd rfl (same_trans H (CancelledHoleAudit2325.cancel_mul_inv _ _ B))) N

#print axioms compilerReceipt
end CoefficientPole.GuardedJetCompiler0050
