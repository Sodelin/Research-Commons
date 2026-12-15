import UnitPowerModulus
import CofinalChartOrder
import CofinalChartSemantic
set_option autoImplicit false
namespace RepresentedUnitPower
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open WindowSlope (le)
open CutHost (Point less rat)
open ClosureTag (Inside)
open RelationalTail (Sep)
open UnitPowerModulus (power chart)
open CofinalChart (forward inverse)

private theorem ext {a b : Value} (v : a.v=b.v) (d : a.d=b.d) : a=b := by
  cases a; cases b; dsimp only at v d; cases v; cases d; rfl

theorem zero (n : Nat) : power (n+1) (atom 0)=atom 0 :=
  ext (UnitPowerModulus.zero_pow n) (UnitPowerModulus.one_pow _)

theorem one (n : Nat) : power (n+1) (atom 1)=atom 1 :=
  ext (UnitPowerModulus.one_pow _) (UnitPowerModulus.one_pow _)

def InUnit (X : Point) := Inside (atom 0) (atom 1) X

def declared_range (n : Nat) {X : Point} (x : InUnit X) :
    Inside (power (n+1) (atom 0)) (power (n+1) (atom 1)) X := by
  rw [zero,one]
  exact x

theorem inverse_exists (n : Nat) {X : Point} (x : InUnit X) :
    ∃ Y : Point, ∃ y : InUnit Y, CutHost.Same (forward (chart n) Y y) X := by
  let Y := inverse (chart n) X (declared_range n x)
  have y := CofinalChart.inverse_inside (chart n) (declared_range n x)
  exact ⟨Y,y,CofinalChart.onto (chart n) (declared_range n x)⟩

theorem inverse_order (n : Nat) {X Y : Point} (x : InUnit X) (y : InUnit Y) :
    less (inverse (chart n) X (declared_range n x)) (inverse (chart n) Y (declared_range n y))
      ↔ less X Y :=
  CofinalChartOrder.inverse_order (chart n) (declared_range n x) (declared_range n y)

theorem inverse_semantic (n : Nat) {X Y : Point} (x : InUnit X) (y : InUnit Y) :
    CutHost.Same (inverse (chart n) X (declared_range n x)) (inverse (chart n) Y (declared_range n y))
      ↔ CutHost.Same X Y :=
  CofinalChartSemantic.inverse_equal (chart n) (declared_range n x) (declared_range n y)

/-- Actual represented inverse at a power of the rational reciprocal,
    with its exact separation thresholds on both sides. -/
theorem represented_witness (n : Nat) {j : Int} (hj : 0<j) :
    ∃ z : Value, ∃ q : InUnit (rat z),
      CutHost.Same (inverse (chart n) (rat z) (declared_range n q)) (rat (ZeroSquareInverseSharp.reciprocal j hj)) ∧
      (∀ k,Sep k (atom 0) z ↔ j^(n+1)≤k) ∧
      (∀ k,Sep k (atom 0) (ZeroSquareInverseSharp.reciprocal j hj) ↔ j≤k) := by
  let x := ZeroSquareInverseSharp.reciprocal j hj
  have l : le (atom 0) x := by
    change (0:Int)*j≤1*1
    rw [zeroTimes]
    exact weak (positive 0)
  have r : le x (atom 1) := by
    change (1:Int)*1≤1*j
    rw [Int.one_mul,Int.one_mul]
    exact hj
  have inside := CofinalChartCompatibility.target_inside (chart n) l r
  have p : InUnit (rat (power (n+1) x)) := by
    rw [zero,one] at inside
    exact inside
  exact ⟨power (n+1) x,p,CofinalChartCompatibility.inverse_rational (chart n) l r (declared_range n p),
    fun k=>zero n ▸ UnitPowerModulus.rank_test n hj k,ZeroSquareInverseSharp.source_rank hj⟩

#print axioms inverse_exists
#print axioms inverse_order
#print axioms inverse_semantic
#print axioms represented_witness
end RepresentedUnitPower
