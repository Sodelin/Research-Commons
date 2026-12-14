import PoleAngle
set_option autoImplicit false
namespace PoleAngle
open SimplePole (K mag eight loSum hiSum lower8 upper8 imag)
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV)
open PlaneTaylor (pt chain check check_iff)
open SegmentFTC (along)
open SegmentMesh (plus coord)
open AdjacentSplice (Same same_trans)
open PolygonMesh (Path Smooth Chords)
open MixedMesh (stage)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open StepMesh (Grid)
open MovingWindow (atom)
open EndpointMotion (add)
open WindowSlope (le)
open CutAudit (lt)
open GaugeLedger (unit telescope)
variable {c m n k : Int} {u w : Vector} {j : Nat}


open WindowSlope (area)
open AdjacentSplice (delta)
open RelationalTail (Sep)
variable {x y z l r : Value}

open SimplePole (node nodeOrder nodeStep eightCode)
open GaugeReplay (carryAdd)
def base (n : Nat) := Int.ofNat (n+1)

theorem nonneg (n i : Nat) : le (atom 0) (node n i) := by
  change 0*_ ≤ Int.ofNat i * 1
  rw [zeroTimes,timesComm,Int.one_mul]
  change Int.NonNeg (Int.ofNat i-0)
  rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  exact Int.NonNeg.mk _

def arcL (n i : Nat) : Value :=
  ⟨8*(base n*p (node n i) (node n (i+1))),
   mag (node n i)*mag (node n (i+1)),mulPos (SimplePole.pos _) (SimplePole.pos _)⟩

def arcU (n i : Nat) : Value :=
  ⟨8*base n,p (node n i) (node n (i+1)),pp (nonneg _ _) (nodeOrder _ _)⟩

def total (f : Nat → Nat → Value) (n : Nat) : Nat → Value
  | 0 => f n 0
  | i+1 => add (total f n i) (f n (i+1))

def lo (n : Nat) := total arcL n n
def hi (n : Nat) := total arcU n n

theorem one (n i : Nat) :
    Chain (node n i) (node n (i+1)) (arcL n i) (arcU n i) := by
  apply Chain.leaf (nonneg n i) (nodeOrder n i)
  · apply same_trans (eightCode _)
    dsimp only [Same,low,d,arcL]
    rw [nodeStep];rfl
  apply same_trans (eightCode _)
  dsimp only [Same,high,d,arcU]
  rw [nodeStep];rfl

theorem blanket (n i : Nat) :
    Chain (node n 0) (node n (i+1)) (total arcL n i) (total arcU n i) := by
  induction i with
  | zero => exact one n _
  | succ i ih => exact .join ih (one n _)

private theorem silent (ax : le (atom 0) x) (e : Same x y) :
    Chain x y (atom 0) (atom 0) := by
  have z : d x y=0 := by unfold d delta; rw [e,diag]
  have b : le x y := by unfold le;rw [e];exact refl _
  apply Chain.leaf ax b
  · apply same_trans (eightCode _)
    dsimp only [Same,low,atom]
    rw [z,zeroTimes,Int.mul_zero,zeroTimes,zeroTimes]
  apply same_trans (eightCode _)
  dsimp only [Same,high,atom]
  rw [z,Int.mul_zero,zeroTimes,zeroTimes]

def pad (t : Value) := add (add (atom 0) t) (atom 0)
theorem pad_same (t : Value) : Same (pad t) t := by
  dsimp only [Same,pad,add,AdjacentSplice.plus,atom]
  have a (k : Int) : k*1=k := by rw [timesComm,Int.one_mul]
  have b (k : Int) : 0+k=k := by rw [comm,Int.add_zero]
  apply anti <;> simp only [zeroTimes,Int.one_mul,a,b,Int.add_zero] <;> exact refl _

theorem grid (n : Nat) :
    Chain (atom 0) (atom 1) (pad (lo n)) (pad (hi n)) := by
  have a : Same (atom 0) (node n 0) := by
    change 0*Int.ofNat (n+1)=0*1
    rw [zeroTimes,zeroTimes]
  have b : Same (node n (n+1)) (atom 1) := timesComm _ _
  exact .join (.join (silent (refl _) a) (blanket n n)) (silent (nonneg n _) b)

def check (n : Nat) (a b : Value) : Bool :=
  let l := lo n
  let u := hi n
  decide (a.v*l.d<l.v*a.d ∧ u.v*b.d<b.v*u.d)

theorem verify {n : Nat} (e : check n x y=true) : Lower imag x ∧ Upper imag y := by
  unfold check at e
  have q := of_decide_eq_true e
  exact sound (grid n) (GaugeReplay.carryLt rfl (pad_same _).symm q.1)
    (GaugeReplay.carryLt (pad_same _).symm rfl q.2)

#print axioms one
#print axioms blanket
#print axioms pad_same
#print axioms grid
#print axioms verify

def tenThousand (x : Int) : Value := ⟨x,10000,positive 9999⟩
#eval check 499 (tenThousand 62831) (tenThousand 62832)
#eval check 9 (tenThousand 62831) (tenThousand 62832)
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem four_places : Lower imag (tenThousand 62831) ∧ Upper imag (tenThousand 62832) :=
  verify (n:=499) (by decide +kernel)
#print axioms four_places
end PoleAngle
