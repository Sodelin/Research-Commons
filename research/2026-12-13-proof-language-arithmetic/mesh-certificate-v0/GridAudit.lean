import NarrowGrid
namespace GridAudit
open NarrowGrid TaggedSplit
def row (n : Nat) (_ : Int) (_ : Nat) := Int.ofNat (n % 2)
def bad : Plan row row := by
  refine ⟨fun m => ⟨(m+1,1,0),Nat.zero_lt_succ _,by change (0:Int)<1; decide,?_,?_⟩⟩
  · intro i _
    dsimp only [row]
    rw [Int.add_zero]
    have z (x : Int) : x≤x := Eq.mpr (congrArg Int.NonNeg (PairArithmetic.diag x)) (Int.NonNeg.mk 0)
    exact ⟨z _,z _,z _,z _⟩
  · change 3 * Int.ofNat (m+1) * 0 < 1
    rw [Int.mul_zero]
    decide
theorem readout (m : Nat) :
    let d := (bad.choose m).val
    ticks (row d.1 d.2.1) d.1 = Int.ofNat d.1 * Int.ofNat (d.1 % 2) := by
  have t (n k : Nat) : ticks (row n 1) k = Int.ofNat k * Int.ofNat (n % 2) := by
    induction k with
    | zero => exact (PairArithmetic.zeroTimes _).symm
    | succ k ih => rw [ticks, ih, PairArithmetic.next];rfl
  exact t (m+1) (m+1)
#print axioms bad
#print axioms readout
end GridAudit
