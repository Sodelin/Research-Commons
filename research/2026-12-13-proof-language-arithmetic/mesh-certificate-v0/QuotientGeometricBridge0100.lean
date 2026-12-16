import RationalJetRemainder0055
import GeometricNames0100
set_option autoImplicit false
namespace CoefficientPole.QuotientGeometricBridge0100
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalProgram (inv)
open RationalShiftFactor0000 (power)
local notation "M" => RealLinear.mul

def defect (b z : Value) : Value := add (atom 1) (neg (M b (inv z)))

def geom (d : Value) : Nat → Value
  | 0 => atom 0
  | j+1 => add (atom 1) (M d (geom d j))

private theorem assoc (a b c : Value) : Same (M (M a b) c) (M a (M b c)) := by
  simp [Same,RealLinear.mul,Int.mul_assoc]
private theorem dist (a b c : Value) : Same (M a (add b c)) (add (M a b) (M a c)) := by
  simp [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_add,Int.add_mul]
private theorem comm (a b : Value) : Same (M a b) (M b a) := by
  simp [Same,RealLinear.mul,Int.mul_comm]
private theorem sumAssoc (a b c : Value) : Same (add a (add b c)) (add (add a b) c) := by
  simp [Same,add,AdjacentSplice.plus,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_add,Int.add_mul,Int.add_assoc]

/-- A finite geometric inverse identity, with no smallness premise. -/
theorem telescope (d : Value) (j : Nat) :
    Same (add (M (add (atom 1) (neg d)) (geom d j)) (power d j)) (atom 1) := by
  let s := add (atom 1) (neg d)
  induction j with
  | zero => simp [geom,power,Same,atom,RealLinear.mul,add,AdjacentSplice.plus]
  | succ j I =>
    change Same (add (M s (add (atom 1) (M d (geom d j)))) (M d (power d j))) (atom 1)
    have M0 : Same (M s (atom 1)) s := by simp [Same,RealLinear.mul,atom]
    have M1 := same_trans (assoc s d (geom d j)).symm
      (same_trans (prod (comm s d) rfl) (assoc d s (geom d j)))
    have C : Same (add s d) (atom 1) := by
      simp [s,Same,add,AdjacentSplice.plus,atom,neg,Int.neg_mul,Int.mul_comm]
      rw [Int.mul_add,Int.mul_neg,Int.mul_comm d.d d.v,Int.add_assoc,Int.add_left_neg,Int.add_zero]
    exact same_trans (carryAdd (same_trans (dist s _ _) (carryAdd M0 M1)) rfl)
      (same_trans (sumAssoc s _ _).symm
        (same_trans (carryAdd rfl (same_trans (dist d _ _).symm
          (same_trans (prod rfl I) (by simp [Same,RealLinear.mul,atom])))) C))

private theorem cancelDefect (b z : Value) :
    Same (add (atom 1) (neg (defect b z))) (M b (inv z)) := by
  let v := M b (inv z)
  change Same (add (atom 1) (neg (add (atom 1) (neg v)))) v
  simp [Same,add,AdjacentSplice.plus,atom,neg,Int.neg_add,Int.mul_assoc,Int.mul_comm]
  rw [←Int.add_assoc,Int.add_right_neg,Int.zero_add,Int.mul_comm]

/-- A geometric approximation to the quotient plus an exact remainder.
    Smallness of the defect is separate and can be derived locally from
    a nonzero denominator anchor. -/
theorem exact (a b z : Value) (j : Nat) (B : b.v≠0) :
    let d := defect b z
    Same (M a (inv b))
      (add (M (M a (inv z)) (geom d j)) (M (power d j) (M a (inv b)))) := by
  dsimp only
  let d := defect b z
  let v := M a (inv b)
  have F : Same (M v (M b (inv z))) (M a (inv z)) := by
    have E : Same (M v (M b (inv z))) (M (M b a) (M (inv b) (inv z))) := by
      simp [v,Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    exact same_trans E (same_trans (assoc (M b a) (inv b) (inv z)).symm
      (prod (CancelledHoleAudit2325.cancel_mul_inv b a B) rfl))
  have T := same_trans (prod rfl (telescope d j).symm)
    (same_trans (dist v _ _) (carryAdd
      (same_trans (assoc v _ _).symm (prod (same_trans (prod rfl (cancelDefect b z)) F) rfl))
      (comm v _)))
  exact same_trans (by simp [v,Same,RealLinear.mul,atom] : Same v (M v (atom 1))) T

theorem error (a b z : Value) (j : Nat) (B : b.v≠0) (L : Int)
    (H : 2*SquarefreeGuardTransfer.mag (defect b z).v≤(defect b z).d)
    (P : SquarefreeGuardTransfer.mag (M a (inv b)).v≤L*(M a (inv b)).d) :
    GeometricNames0100.Error j L (M (M a (inv z)) (geom (defect b z) j)) (M a (inv b)) := by
  let d := defect b z
  let u := M (M a (inv z)) (geom d j)
  let v := M a (inv b)
  let p := power d j
  let e := M p v
  have A : Same v (add u e) := exact a b z j B
  have Q : Same (add v (neg u)) e := by
    have T := carryAdd A (show Same (neg u) (neg u) from rfl)
    exact same_trans T (by simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]; omega)
  have C := SquarefreeGuardTransfer.same_mag Q
  change SquarefreeGuardTransfer.mag (v.v*u.d + -u.v*v.d)*e.d =
      SquarefreeGuardTransfer.mag e.v*(v.d*u.d) at C
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm v.d u.d] at C
  have W := GeometricNames0100.halfPower d H j
  have T : (2:Int)^j*SquarefreeGuardTransfer.mag e.v ≤ L*e.d := by
    have E : SquarefreeGuardTransfer.mag (p.v*v.v)=SquarefreeGuardTransfer.mag p.v*SquarefreeGuardTransfer.mag v.v := by
      unfold SquarefreeGuardTransfer.mag; rw [Int.natAbs_mul]; exact Int.ofNat_mul _ _
    change (2:Int)^j*SquarefreeGuardTransfer.mag (p.v*v.v)≤L*(p.d*v.d)
    rw [E,←Int.mul_assoc]
    calc
      _ ≤ p.d*SquarefreeGuardTransfer.mag v.v := Int.mul_le_mul_of_nonneg_right W (Int.ofNat_zero_le _)
      _ ≤ p.d*(L*v.d) := Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt p.pos)
      _ = _ := by ac_rfl
  unfold GeometricNames0100.Error
  change (2:Int)^j*SquarefreeGuardTransfer.mag (v.v*u.d-u.v*v.d)≤L*(u.d*v.d)
  apply Int.le_of_mul_le_mul_right _ e.pos
  rw [Int.mul_assoc,C]
  have W0 := Int.mul_le_mul_of_nonneg_right T (Int.le_of_lt (Int.mul_pos u.pos v.pos))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using W0

#print axioms error
#print axioms telescope
#print axioms exact
end CoefficientPole.QuotientGeometricBridge0100
