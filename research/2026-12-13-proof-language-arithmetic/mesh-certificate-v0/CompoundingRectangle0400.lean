import LogMultiplication0335
import LogUniformSlope0340
set_option autoImplicit false
namespace CoefficientPole.CompoundingRectangle0400
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (area le)
open CutAudit (lt)
open LogPositivity0335 (interval)
open ReciprocalOrder0330 (invPos)
open RationalProgram (inv)
open RelationalTail (Late)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open SymbolicResidual0015 (disp)
local notation "M" => RealLinear.mul

def step (n : Int) (N : 0<n) : Value := ⟨n+1,n,N⟩
def unit (n : Int) (N : 0<n) : Value := ⟨1,n,N⟩

theorem stepHigh (n : Int) (N : 0<n) : lt (atom 1) (step n N) := by
  change 1*n<(n+1)*1
  rw [Int.one_mul,Int.mul_one]
  exact Int.lt_add_one_iff.mpr (Int.le_refl _)

theorem sampleCaps {n : Int} (N : 0<n) {i : Nat} {w : Value}
    (W : Late (interval (atom 1) (step n N)) i w) :
    le (⟨n,n+1,Int.add_pos N (by decide)⟩ : Value) (M (atom n) w) ∧
      le (M (atom n) w) (atom 1) := by
  have H := LogPositivity0335.bounds (show 0<(atom 1).v by decide) W
  let d := disp (atom 1) (step n N)
  have DV : d.v=1 := by
    change (n+1)*1+(-1)*n=1
    rw [Int.mul_one,Int.neg_mul,Int.one_mul]
    omega
  have DD : d.d=n := Int.mul_one _
  have P : 0<(step n N).v := Int.add_pos N (by decide)
  obtain ⟨X,Y⟩ := H
  rw [TernarySecantControl0215.areaEq,invPos P] at X
  rw [TernarySecantControl0215.areaEq,invPos (show 0<(atom 1).v by decide)] at Y
  change d.v*n*w.d ≤ w.v*(d.d*(n+1)) at X
  change w.v*(d.d*1) ≤ d.v*1*w.d at Y
  rw [DV,DD,Int.one_mul] at X
  rw [DV,DD,Int.mul_one,Int.one_mul] at Y
  constructor
  · change n*(1*w.d) ≤ (n*w.v)*(n+1)
    rw [Int.one_mul]
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using X
  · change (n*w.v)*1 ≤ 1*(1*w.d)
    simpa only [Int.one_mul,Int.mul_one,Int.mul_comm] using Y
def deficit (n : Int) (w : Value) : Value := add (atom 1) (neg (M (atom n) w))

/-- Height-one compounding error, at every finite mesh readout.
    The upper and lower rectangles use exactly 1 and 1/(1+1/n). -/
theorem deficitCaps {n : Int} (N : 0<n) {i : Nat} {w : Value}
    (W : Late (interval (atom 1) (step n N)) i w) :
    le (atom 0) (deficit n w) ∧ le (deficit n w) (unit (n+1) (Int.add_pos N (by decide))) := by
  obtain ⟨X,Y⟩ := sampleCaps N W
  change n*(1*w.d) ≤ (n*w.v)*(n+1) at X
  change (n*w.v)*1 ≤ 1*(1*w.d) at Y
  simp only [Int.one_mul,Int.mul_one] at X Y
  constructor
  · change 0*(1*(1*w.d)) ≤ (1*(1*w.d)+(-(n*w.v))*1)*1
    simp only [Int.zero_mul,Int.one_mul,Int.mul_one]
    omega
  · change (1*(1*w.d)+(-(n*w.v))*1)*(n+1) ≤ 1*(1*(1*w.d))
    simp only [Int.one_mul,Int.mul_one,Int.add_mul,Int.neg_mul]
    rw [Int.mul_add,Int.mul_one,Int.mul_comm w.d n]
    omega

#print axioms sampleCaps
#print axioms deficitCaps
end CoefficientPole.CompoundingRectangle0400

