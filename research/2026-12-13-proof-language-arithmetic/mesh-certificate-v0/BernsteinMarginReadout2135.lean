import BernsteinMarginCompleteness2130
set_option autoImplicit false
namespace CoefficientPole.BernsteinMarginReadout2135
open BernsteinGeneric2035 (eval)
open BernsteinLeafMinimum (leafMin)
open BernsteinMarginCompleteness2130 (Uniform)
open BernsteinEnvelope2105 (cap)

theorem evalScale (d : Nat) (c : Nat → Int) (g u v : Int) :
    eval (fun i => g*c i) u v d = g*eval c u v d := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    unfold eval
    have A := ih c
    have B := ih (fun i => c (i+1))
    change u*eval (fun i => g*c i) u v d +
      v*eval (fun i => g*c (i+1)) u v d = _
    rw [A,B,Int.mul_add]
    congr 1 <;> ac_rfl

def stock (d n : Nat) : Int := ((2:Int)^d)^n

theorem exactReadout (d n : Nat) (c : Nat → Int) :
    Uniform d c (leafMin d n c) (stock d n) := by
  let G := stock d n
  let m := leafMin d n c
  have P : 0<G := Int.pow_pos (Int.pow_pos (by decide))
  have R : BernsteinLower2110.runLower d m (fun i => G*c i) n=true := by
    apply (BernsteinLeafScale2120.exactThreshold d n m _).mpr
    rw [BernsteinLeafMinimum.leaf_scale (Int.le_of_lt P) d n c]
    exact Int.le_refl _
  have C : BernsteinRecursiveGeneric2040.run d m (cap (fun i => G*c i) d) (fun i => G*c i) n=true := by
    rwa [BernsteinLower2110.automatic_equivalence]
  intro u v U V _
  have S := (BernsteinRecursiveGeneric2040.sound d n C u v U V).1
  rw [evalScale] at S
  exact S

theorem iffMargin (d : Nat) (c : Nat → Int) :
    (∃ n, 0<leafMin d n c) ↔ ∃ m q : Int, 0<m ∧ 0<q ∧ Uniform d c m q := by
  constructor
  · intro H
    obtain ⟨n,P⟩ := H
    exact ⟨leafMin d n c,stock d n,P,Int.pow_pos (Int.pow_pos (by decide)),exactReadout d n c⟩
  · intro H
    obtain ⟨m,q,M,Q,U⟩ := H
    exact ⟨_,BernsteinMarginCompleteness2130.autoEnough d c m q M Q U⟩

#print axioms exactReadout
#print axioms iffMargin
end CoefficientPole.BernsteinMarginReadout2135
