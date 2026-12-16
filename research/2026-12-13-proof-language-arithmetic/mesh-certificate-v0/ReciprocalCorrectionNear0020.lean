import SymbolicResidual0015
set_option autoImplicit false
namespace CoefficientPole.ReciprocalCorrectionNear0020
open ModulusZone (Value)
open AdjacentSplice (Same)
open EndpointMotion (add)
open MovingWindow (Near)
open RelationalTail (Sep)
open SquarefreeGuardTransfer (mag)
local notation:70 a " ⊗ " b => RealLinear.mul a b

private theorem magMul (a b : Int) : mag (a*b)=mag a*mag b := by
  unfold mag
  rw [Int.natAbs_mul]
  exact Int.ofNat_mul _ _

theorem differenceStocks {s z w c : Value} (A : Same (add (s ⊗ z) c) (s ⊗ w)) :
    s.v*(w.v*z.d-z.v*w.d)*c.d=c.v*s.d*(z.d*w.d) := by
  change (s.v*z.v*c.d+c.v*(s.d*z.d))*(s.d*w.d) =
    (s.v*w.v)*((s.d*z.d)*c.d) at A
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt s.pos)
  have L : s.d*(s.v*(w.v*z.d-z.v*w.d)*c.d)=
      (s.v*w.v)*((s.d*z.d)*c.d)-(s.v*z.v*c.d)*(s.d*w.d) := by
    simp only [Int.mul_sub,Int.sub_mul]
    congr 1 <;> ac_rfl
  have R : s.d*(c.v*s.d*(z.d*w.d))=(c.v*(s.d*z.d))*(s.d*w.d) := by ac_rfl
  rw [L,R,←A,Int.add_mul]
  omega

/-- Exact cross-correction becomes a metric comparison once its
    correction is small relative to the two denominator stocks. -/
theorem near {s z w c : Value} {j : Int} (J : 0<j)
    (A : Same (add (s ⊗ z) c) (s ⊗ w))
    (B : j*mag c.v*s.d<mag s.v*c.d) : Near j z w := by
  have E := congrArg mag (differenceStocks A)
  have Pstock (x : Value) : mag x.d=x.d := Int.natAbs_of_nonneg (Int.le_of_lt x.pos)
  simp only [magMul,Pstock] at E
  change mag s.v*mag (w.v*z.d-z.v*w.d)*c.d=mag c.v*s.d*(z.d*w.d) at E
  have P : 0<z.d*w.d := Int.mul_pos z.pos w.pos
  have F (H : z.d*w.d≤j*mag (w.v*z.d-z.v*w.d)) : False := by
    have Q := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left H (Int.ofNat_zero_le s.v.natAbs))
      (Int.le_of_lt c.pos)
    change mag s.v*(z.d*w.d)*c.d≤mag s.v*(j*mag (w.v*z.d-z.v*w.d))*c.d at Q
    rw [show mag s.v*(z.d*w.d)*c.d=(mag s.v*c.d)*(z.d*w.d) by ac_rfl,
      show mag s.v*(j*mag (w.v*z.d-z.v*w.d))*c.d=j*(mag s.v*mag (w.v*z.d-z.v*w.d)*c.d) by ac_rfl,
      E,←Int.mul_assoc] at Q
    exact Int.not_le_of_gt (Int.mul_lt_mul_of_pos_right B P) (by simpa only [Int.mul_assoc] using Q)
  constructor
  · intro H
    have V := RelationalTail.pos J H
    change z.d*w.d ≤ j*(w.v*z.d-z.v*w.d) at H
    have Q : mag (w.v*z.d-z.v*w.d)=w.v*z.d-z.v*w.d :=
      Int.natAbs_of_nonneg (by omega)
    exact F (Q.symm ▸ H)
  · intro H
    have V := RelationalTail.pos J H
    change w.d*z.d ≤ j*(z.v*w.d-w.v*z.d) at H
    rw [Int.mul_comm w.d z.d] at H
    have Q : mag (w.v*z.d-z.v*w.d)= z.v*w.d-w.v*z.d := by
      change Int.ofNat (w.v*z.d-z.v*w.d).natAbs=_
      rw [←Int.natAbs_neg,Int.neg_sub]
      exact Int.natAbs_of_nonneg (by omega)
    exact F (Q.symm ▸ H)

theorem sufficient {d b n r : Value} {j L k : Int} (J : 0<j) (L0 : 0<L) (K : 0<k)
    (N : mag n.v≤L*n.d) (A : RationalProgram.Away k b)
    (R : (j*L*k)*mag r.v*d.d < mag d.v*r.d) :
    j*mag (n ⊗ r).v*(d ⊗ b).d < mag (d ⊗ b).v*(n ⊗ r).d := by
  have B := (SquarefreeGuardTransfer.away_mag K).mp A
  have NM : 0≤mag n.v := Int.ofNat_zero_le _
  have RM : 0≤mag r.v := Int.ofNat_zero_le _
  have JM : 0≤j*mag r.v*d.d :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt J) RM) (Int.le_of_lt d.pos)
  have X := Int.mul_le_mul_of_nonneg_left N JM
  have Y := Int.mul_le_mul_of_nonneg_left B
    (Int.mul_nonneg (Int.mul_nonneg JM (Int.le_of_lt L0)) (Int.le_of_lt n.pos))
  have Z := Int.mul_lt_mul_of_pos_left R (Int.mul_pos n.pos
    (Int.lt_of_not_ge (fun H => Int.not_le_of_gt b.pos
      (Int.le_trans B (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt K) H)))))
  change j*mag (n.v*r.v)*(d.d*b.d)<mag (d.v*b.v)*(n.d*r.d)
  rw [magMul,magMul]
  calc
    _ = ((j*mag r.v*d.d)*mag n.v)*b.d := by ac_rfl
    _ ≤ ((j*mag r.v*d.d)*(L*n.d))*b.d := Int.mul_le_mul_of_nonneg_right X (Int.le_of_lt b.pos)
    _ = ((j*mag r.v*d.d)*L*n.d)*b.d := by ac_rfl
    _ ≤ ((j*mag r.v*d.d)*L*n.d)*(k*mag b.v) := Y
    _ = (n.d*mag b.v)*((j*L*k)*mag r.v*d.d) := by ac_rfl
    _ < (n.d*mag b.v)*(mag d.v*r.d) := Z
    _ = _ := by ac_rfl

theorem fromResidualScale {d b n r : Value} {j L k : Int}
    (J : 0<j) (L0 : 0<L) (K : 0<k) (D : d.v≠0)
    (N : mag n.v≤L*n.d) (A : RationalProgram.Away k b)
    (R : ¬RationalProgram.Away ((j*L*k)*d.d) r) :
    j*mag (n ⊗ r).v*(d ⊗ b).d < mag (d ⊗ b).v*(n ⊗ r).d := by
  have H := Int.mul_pos (Int.mul_pos (Int.mul_pos J L0) K) d.pos
  have T : ((j*L*k)*d.d)*mag r.v < r.d :=
    Int.lt_of_not_ge (fun W => R ((SquarefreeGuardTransfer.away_mag H).mpr W))
  have D1 : 1≤mag d.v := Int.ofNat_le.mpr (Int.natAbs_pos.mpr D)
  have V := Int.mul_le_mul_of_nonneg_right D1 (Int.le_of_lt r.pos)
  rw [Int.one_mul] at V
  apply sufficient J L0 K N A
  rw [Int.mul_right_comm (j*L*k) (mag r.v) d.d]
  exact Int.lt_of_lt_of_le T V

#print axioms fromResidualScale
#print axioms sufficient
#print axioms differenceStocks
#print axioms near
end CoefficientPole.ReciprocalCorrectionNear0020
