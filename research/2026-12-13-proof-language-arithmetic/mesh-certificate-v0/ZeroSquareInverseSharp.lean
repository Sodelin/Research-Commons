import ZeroSquareBiModulus
set_option autoImplicit false
namespace ZeroSquareInverseSharp
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open RelationalTail (Sep)
open MovingWindow (atom)
open SquareTaggedTransport (sq)
open ClosureTag (Inside)
open CutHost (Point)
def reciprocal (j : Int) (hj : 0<j) : Value := ⟨1,j,hj⟩

theorem source_rank {j : Int} (hj : 0<j) (k : Int) :
    Sep k (atom 0) (reciprocal j hj) ↔ j≤k := by
  change 1*j≤k*(1*1-0*j) ↔ j≤k
  rw [Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
    show (1:Int)*1=1 from rfl,timesComm k 1,Int.one_mul]

theorem image_rank {j : Int} (hj : 0<j) (k : Int) :
    Sep k (sq (atom 0)) (sq (reciprocal j hj)) ↔ j*j≤k := by
  change (1*1)*(j*j)≤k*((1*1)*(1*1)-(0*0)*(j*j)) ↔ j*j≤k
  rw [show (1:Int)*1=1 from rfl,Int.one_mul,zeroTimes,zeroTimes,
    Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,show (1:Int)*1=1 from rfl,timesComm k 1,Int.one_mul]

theorem optimal {j : Int} (hj : 0<j) (k : Int) :
    (∀ x y,le (atom 0) x → le y (atom 1) → Sep j x y → Sep k (sq x) (sq y)) ↔ j*j≤k := by
  constructor
  · intro h
    have lo : le (atom 0) (atom 0) := refl _
    have hi : le (reciprocal j hj) (atom 1) := by
      change (1:Int)*1≤1*j
      rw [Int.one_mul,Int.one_mul]
      exact hj
    exact (image_rank hj k).mp (h _ _ lo hi ((source_rank hj j).mpr (refl _)))
  · intro h x y p q e
    have S := ZeroSquareBiModulus.inverse_quadratic hj p e
    exact tri S (rightScale ((gap _ _).mp (RelationalTail.pos (mulPos hj hj) S)) h)

theorem sqrt_exists {Z : Point} (h : Inside (atom 0) (atom 1) Z) :
    ∃ X : Point, ∃ p : Inside (atom 0) (atom 1) X,
      CutHost.Same (BiModularChart.forward ZeroSquareBiModulus.chart X p) Z :=
  ⟨BiModularChart.inverse ZeroSquareBiModulus.chart Z h,
    BiModularChart.inverse_inside ZeroSquareBiModulus.chart h,BiModularChart.onto ZeroSquareBiModulus.chart h⟩

#print axioms source_rank
#print axioms image_rank
#print axioms optimal
#print axioms sqrt_exists
end ZeroSquareInverseSharp
