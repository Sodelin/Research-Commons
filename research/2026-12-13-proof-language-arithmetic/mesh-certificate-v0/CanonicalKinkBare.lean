import LocalSecantAdmission
set_option autoImplicit false
namespace CanonicalKinkBare
open ModulusZone (Value)
open MovingWindow (atom Near)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open AdjacentSplice (Same delta)
open SignedOrderCore PairArithmetic

private theorem mulOne (x : Int) : x*1=x := (timesComm x 1).trans (Int.one_mul x)
private theorem negMul (x y : Int) : (-x)*y= -(x*y) := by
  rw [timesComm (-x) y,timesNeg,timesComm y x]
private theorem subZero (x : Int) : x-0=x := by
  rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
private theorem zeroSub (x : Int) : 0-x= -x := by
  rw [Int.sub_eq_add_neg,comm,Int.add_zero]

def kink (x : Value) : Value := if 0<x.v then x else atom 0

def left (n : Nat) : Value := ⟨-1,Int.ofNat n+2,positive (n+1)⟩
def right (n : Nat) : Value := ⟨1,Int.ofNat n+2,positive (n+1)⟩

theorem seam_value : Same (kink (atom 0)) (atom 0) := rfl

private theorem points (n : Nat) :
    InWindow (left n) (atom (-1)) (atom 1) ∧
    InWindow (atom 0) (atom (-1)) (atom 1) ∧
    InWindow (right n) (atom (-1)) (atom 1) ∧
    Near (Int.ofNat n+1) (left n) (atom 0) ∧ Near (Int.ofNat n+1) (atom 0) (right n) := by
  let k : Int := Int.ofNat n+1
  let d : Int := Int.ofNat n+2
  have hk : 0<k := positive n
  have hd : k<d := by
    change Int.NonNeg ((Int.ofNat n+2)-((Int.ofNat n+1)+1))
    rw [asc,show (1:Int)+1=2 from rfl,diag]
    exact Int.NonNeg.mk 0
  have h0 : 0<d := weakStrict (weak hk) hd
  have h1 : (1:Int)≤d := h0
  have negk : -k≤0 := by
    have p := negOrder (weak hk)
    rw [Int.neg_zero] at p
    exact p
  have hneg : ¬d≤-k := fun u=>noLt (tri u negk) h0
  have hpos : ¬d≤k := fun u=>noLt u hd
  unfold InWindow le Near RelationalTail.Sep
  dsimp only [left,right,atom]
  repeat first | rw [mulOne] | rw [Int.one_mul] | rw [zeroTimes] | rw [Int.mul_zero] | rw [subZero] | rw [zeroSub] | rw [Int.neg_neg] | rw [timesNeg]
  refine ⟨⟨?_,?_⟩,⟨by decide,by decide⟩,⟨?_,h1⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [negMul,Int.one_mul]; exact negOrder h1
  · exact tri (by decide : (-1:Int)≤0) (weak h0)
  · rw [negMul,Int.one_mul]
    exact tri (negOrder (weak h0)) (by decide : (0:Int)≤1)
  · exact hpos
  · exact hneg
  · exact hpos
  · exact hneg

theorem left_exact (D : Value → Value) (n : Nat) :
    Same (atom 0) (CanonicalSecant.reading kink D (left n) (atom 0)) := by
  apply CanonicalSecant.unique_off (F:=kink)
  · change ¬((-1:Int)*1=0*(Int.ofNat n+2)); rw [mulOne,zeroTimes];decide
  dsimp only [Same,area,delta,kink,CanonicalSecant.change,EndpointMotion.add,AdjacentSplice.plus,
    OrientedCut.neg,left,atom]
  rw [if_neg (by decide : ¬(0:Int)<0),if_neg (by decide : ¬(0:Int)<(-1)),Int.mul_zero,zeroTimes]
  change (0:Int)=(0*1+(-0)*1)*(1*(Int.ofNat n+2)*1)
  rw [Int.neg_zero,zeroTimes,Int.add_zero,zeroTimes]

theorem right_exact (D : Value → Value) (n : Nat) :
    Same (atom 1) (CanonicalSecant.reading kink D (atom 0) (right n)) := by
  apply CanonicalSecant.unique_off (F:=kink)
  · change ¬((0:Int)*(Int.ofNat n+2)=1*1)
    rw [zeroTimes,mulOne];decide
  dsimp only [Same,area,delta,kink,CanonicalSecant.change,EndpointMotion.add,AdjacentSplice.plus,
    OrientedCut.neg,right,atom]
  rw [if_pos (by decide : (0:Int)<1),if_neg (by decide : ¬(0:Int)<0)]
  repeat first | rw [mulOne] | rw [Int.one_mul] | rw [zeroTimes] | rw [Int.mul_zero] | rw [subZero] | rw [Int.neg_zero] | rw [Int.add_zero]

/-- A shared value and two separately affine pieces do not imply a
    single two-endpoint secant modulus. No diagonal choice can repair it. -/
theorem no_modulus (D : Value → Value) :
    ¬CanonicalSecant.HasMod (CanonicalSecant.reading kink D) (atom (-1)) (atom 1) := by
  intro h
  obtain ⟨n,m⟩ := h 1 (positive 0)
  obtain ⟨x,o,y,lo,hi⟩ := points n
  have u := m (left n) (atom 0) (atom 0) (right n) x o o y lo hi
  exact u.1 (GaugeReplay.carrySep (left_exact D n) (right_exact D n) (show RelationalTail.Sep 1 (atom 0) (atom 1) from refl _))

#print axioms points
#print axioms seam_value
#print axioms left_exact
#print axioms right_exact
#print axioms no_modulus
end CanonicalKinkBare

