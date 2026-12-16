import TernarySecantControl0215
import OrdinaryTag
set_option autoImplicit false
namespace CoefficientPole.RationalMeshMean0235
open ModulusZone (Value)
open AdjacentSplice (Same same_trans delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open MovingWindow (Near atom)
open RationalProgram (inv)
open SymbolicResidual0015 (disp)
open OrdinaryTag (Sum positive_span)
open GaugeReplay (carryLt)
open CubicTiltFTC (prod)
local notation "M" => RealLinear.mul

def mean (u v sum : Value) : Value := M sum (inv (disp u v))

private theorem mulStrict {d p q : Value} (D : 0<d.v) (Q : lt p q) :
    lt (M d p) (M d q) := by
  change p.v*q.d<q.v*p.d at Q
  change (d.v*p.v)*(d.d*q.d)<(d.v*q.v)*(d.d*p.d)
  have H := Int.mul_lt_mul_of_pos_left Q (Int.mul_pos D d.pos)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using H

private theorem reflectStrict {d p q : Value} (D : 0<d.v) (Q : lt (M d p) (M d q)) : lt p q := by
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Int.mul_pos D d.pos))
  change (d.v*p.v)*(d.d*q.d)<(d.v*q.v)*(d.d*p.d) at Q
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using Q

private theorem sumStrict {p q r s : Value} (P : lt p r) (Q : lt q s) :
    lt (add p q) (add r s) := by
  change p.v*r.d<r.v*p.d at P
  change q.v*s.d<s.v*q.d at Q
  have H := Int.mul_lt_mul_of_pos_right P (Int.mul_pos q.pos s.pos)
  have I := Int.mul_lt_mul_of_pos_right Q (Int.mul_pos p.pos r.pos)
  have T := Int.add_lt_add H I
  simpa only [lt,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using T

theorem positiveGap {u v : Value} (H : lt u v) : 0<(disp u v).v := by
  change u.v*v.d<v.v*u.d at H
  change 0<v.v*u.d+(-u.v)*v.d
  rw [Int.neg_mul]
  omega

private theorem areaStrict {u v c d : Value} (UV : lt u v) (H : lt c d) :
    lt (area u v c) (area u v d) := by
  rw [TernarySecantControl0215.areaEq,TernarySecantControl0215.areaEq]
  exact mulStrict (positiveGap UV) H

private theorem scaleMean {u v w : Value} (UV : lt u v) :
    Same (area u v (mean u v w)) w := by
  let t := disp u v
  have T : t.v≠0 := Int.ne_of_gt (positiveGap UV)
  rw [TernarySecantControl0215.areaEq]
  refine same_trans ?_ (CancelledHoleAudit2325.cancel_mul_inv t w T)
  simp only [mean,t,Same,RealLinear.mul,Int.mul_assoc]

/-- Arbitrary tagged partitions: the integrated band follows by
    telescoping widths, not by a bound on the number of cells. -/
theorem integratedBand {G : Value → Value → Prop} {k : Int} {u v w low high : Value}
    (S : Sum G k u v w)
    (B : ∀ t z, le u t → le t v → G t z → lt low z ∧ lt z high) :
    lt (area u v low) w ∧ lt w (area u v high) := by
  induction S with
  | leaf UV Fine UT TV G =>
    have E := B _ _ UT TV G
    exact ⟨areaStrict UV E.1,areaStrict UV E.2⟩
  | @join u v z p q U V IU IV =>
    have UV := SignedOrderCore.weak (positive_span U)
    have VZ := SignedOrderCore.weak (positive_span V)
    have A := IU (fun t y UT TV G => B t y UT (Spike.Stack.transV TV VZ) G)
    have C := IV (fun t y VT TZ G => B t y (Spike.Stack.transV UV VT) TZ G)
    have L := GaugeLedger.telescope u v z low
    have R := GaugeLedger.telescope u v z high
    exact ⟨carryLt L rfl (sumStrict A.1 C.1),carryLt rfl R (sumStrict A.2 C.2)⟩

/-- Cancel the interval width only after verifying it is positive. -/
theorem band {G : Value → Value → Prop} {k : Int} {u v w low high : Value}
    (S : Sum G k u v w)
    (B : ∀ t z, le u t → le t v → G t z → lt low z ∧ lt z high) :
    lt low (mean u v w) ∧ lt (mean u v w) high := by
  have UV := positive_span S
  have C := scaleMean (w:=w) UV
  have E := integratedBand S B
  have A := carryLt (show Same (area u v low) (area u v low) from rfl) C.symm E.1
  have B := carryLt C.symm (show Same (area u v high) (area u v high) from rfl) E.2
  rw [TernarySecantControl0215.areaEq,TernarySecantControl0215.areaEq] at A B
  exact ⟨reflectStrict (positiveGap UV) A,reflectStrict (positiveGap UV) B⟩

/-- If every graph value in the interval is near one reference value,
    the arbitrary rational Riemann mean is equally near that value.
    No factor reciprocal to the shrinking width remains in the error. -/
theorem nearTag {G : Value → Value → Prop} {k j : Int} {u v w d : Value}
    (S : Sum G k u v w) (J : 0<j)
    (O : ∀ t z, le u t → le t v → G t z → Near j z d) :
    Near j (mean u v w) d := by
  apply (GaugeBalls.interval J).mp
  exact band S (fun t z A B H => (GaugeBalls.interval J).mpr (O t z A B H))

#print axioms integratedBand
#print axioms band
#print axioms nearTag
end CoefficientPole.RationalMeshMean0235
