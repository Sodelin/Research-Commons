import DyadicRescaleAudit2115
import RawRowScale2115
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096
namespace CoefficientPole.DyadicLeafAudit
open AutomaticCapAudit (a b miss)
open CompactEagerFTC (compact check)
open BernsteinSplitGeneric2040 (left right)
def minimum (c : Nat → Int) : Nat → Int
  | 0 => c 0
  | n+1 => min (minimum c n) (c (n+1))
def leafMin (d : Nat) (c : Nat → Int) : Nat → Int
  | 0 => minimum c d
  | h+1 => min (leafMin d (left d c) h) (leafMin d (right d c) h)
def c := CompiledBernsteinWindow.controls a b (compact miss)
def scan (h : Nat) := leafMin 3 c h
open DyadicRescaleAudit (trial)
open RawRowScale2115 (scale)
#eval (List.range 4).map scan
def atScale (s : Int) (h : 0<s) (n : Nat) := trial (scale s h miss) 1 n
theorem minima : scan 0 = -4 ∧ scan 1 = -4 ∧ scan 2 = 24 ∧ scan 3 = 304 := by decide
theorem threshold2 (s : Int) : 64 ≤ s*scan 2 ↔ 3≤s := by
  rw [minima.2.2.1]
  constructor
  · intro H
    apply Int.le_of_not_gt
    intro H'
    have G : s ≤ (2:Int) := Int.lt_add_one_iff.mp H'
    have F : s*24 ≤ (2:Int)*24 := Int.mul_le_mul_of_nonneg_right G (by decide)
    exact (by decide : ¬ (64:Int)≤2*24) (Int.le_trans H F)
  · intro H
    exact Int.le_trans (by decide : (64:Int)≤3*24) (Int.mul_le_mul_of_nonneg_right H (by decide))
theorem threshold3 (s : Int) : 512 ≤ s*scan 3 ↔ 2≤s := by
  rw [minima.2.2.2]
  constructor
  · intro H
    apply Int.le_of_not_gt
    intro H'
    have G : s ≤ (1:Int) := Int.lt_add_one_iff.mp H'
    have F : s*304 ≤ (1:Int)*304 := Int.mul_le_mul_of_nonneg_right G (by decide)
    exact (by decide : ¬ (512:Int)≤1*304) (Int.le_trans H F)
  · intro H
    exact Int.le_trans (by decide : (512:Int)≤2*304) (Int.mul_le_mul_of_nonneg_right H (by decide))
theorem compactReplays : atScale 2 (by decide) 2=false ∧ atScale 3 (by decide) 2=true ∧
    atScale 4 (by decide) 2=true ∧ atScale 64 (by decide) 2=true ∧
    atScale 2 (by decide) 3=true := by decide
#print axioms minima
#print axioms threshold2
#print axioms threshold3
#print axioms compactReplays
end CoefficientPole.DyadicLeafAudit
