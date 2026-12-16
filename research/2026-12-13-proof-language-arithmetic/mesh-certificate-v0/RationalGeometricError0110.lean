import RationalResidualGrowth0110
import ScaledPowerBound0100
import RationalJetPrefix0055
set_option autoImplicit false
namespace CoefficientPole.RationalGeometricError0110
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open HigherQuotientRemainder0050 (head slots residual)
open RationalJetPrefix0055 (jet)
open RationalShiftFactor0000 (power)
open FiniteHornerModulus (eval)
open FiniteIntervalBounds (Bounded bounded_mul)
open SquarefreeGuardTransfer (mag same_mag)
open RationalProgram (Away inv)
open AdjacentSplice (Same same_trans)
open WindowOscillation (InWindow)
open EndpointMotion (add)
open OrientedCut (neg)
open ScaledPowerBound0100 (magMul)
local notation "M" => RealLinear.mul

private theorem mag_eq (x : Int) : x=mag x ∨ x= -mag x := Int.natAbs_eq x

private theorem guardMag {s : Int} {x : Value} (S : 0≤s) (H : Away s x) :
    x.d≤s*mag x.v := by
  have NN : 0≤mag x.v := Int.ofNat_zero_le _
  rcases H with H|H
  · refine Int.le_trans H (Int.mul_le_mul_of_nonneg_left ?_ S)
    rcases mag_eq x.v with e|e <;> omega
  · refine Int.le_trans H (Int.mul_le_mul_of_nonneg_left ?_ S)
    rcases mag_eq x.v with e|e <;> omega

private theorem guardOfMag {s : Int} {x : Value} (H : x.d≤s*mag x.v) : Away s x := by
  rcases mag_eq x.v with e|e
  · exact Or.inl (e.symm ▸ H)
  · have E : mag x.v = -x.v := by omega
    exact Or.inr (E ▸ H)

private theorem guardNZ {s : Int} {x : Value} (H : Away s x) : x.v ≠ 0 := by
  intro Z
  have p := x.pos
  rcases H with H|H <;> simp only [Z,Int.neg_zero,Int.mul_zero] at H <;> omega

private theorem powerGuard (x : Value) (s : Int) (S : 0≤s) (H : Away s x) (j : Nat) :
    (power x j).d≤s^j*mag (power x j).v := by
  induction j with
  | zero => exact Int.le_refl _
  | succ j ih =>
    change x.d*(power x j).d≤s^(j+1)*mag (x.v*(power x j).v)
    rw [Int.pow_succ,magMul]
    calc
      _ ≤ (s*mag x.v)*(s^j*mag (power x j).v) :=
        Int.mul_le_mul (guardMag S H) ih (Int.le_of_lt (power x j).pos)
          (Int.mul_nonneg S (Int.ofNat_zero_le _))
      _ = _ := by ac_rfl

private theorem productGuard (x y : Value) {s t : Int} (S : 0≤s)
    (H : x.d≤s*mag x.v) (J : y.d≤t*mag y.v) : Away (s*t) (M x y) := by
  apply guardOfMag
  change x.d*y.d≤s*t*mag (x.v*y.v)
  rw [magMul]
  calc
    _ ≤ (s*mag x.v)*(t*mag y.v) :=
      Int.mul_le_mul H J (Int.le_of_lt y.pos) (Int.mul_nonneg S (Int.ofNat_zero_le _))
    _ = _ := by ac_rfl

private theorem transport (u v e : Value) (H : Same v (add u e)) (j : Nat) (L : Int)
    (T : (2:Int)^j*mag e.v≤L*e.d) : GeometricNames0100.Error j L u v := by
  have Q : Same (add v (neg u)) e := by
    have T := GaugeReplay.carryAdd H (show Same (neg u) (neg u) from rfl)
    exact same_trans T (by simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]; omega)
  have C := same_mag Q
  change mag (v.v*u.d + -u.v*v.d)*e.d = mag e.v*(v.d*u.d) at C
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm v.d u.d] at C
  unfold GeometricNames0100.Error
  apply Int.le_of_mul_le_mul_right _ e.pos
  rw [Int.mul_assoc,C]
  have W := Int.mul_le_mul_of_nonneg_right T (Int.le_of_lt (Int.mul_pos u.pos v.pos))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using W

/-- Error from the full exact remainder, not from an asymptotic expansion.
    The geometric factor is uniform in order and guards division by both stocks. -/
theorem bound (B A : List Value) (h : Value) (s k N L : Int)
    (S : 0<s) (K : 0<k)
    (Bmass : RationalResidualGrowth0110.Mass B N)
    (Amass : RationalResidualGrowth0110.Mass A L)
    (G : Away s (head B)) (D : Away k (eval h B))
    (H : Bounded 1 h) (C : 2*(s*N)*mag h.v≤h.d) (j : Nat) :
    GeometricNames0100.Error j (L*k) (eval h (jet B A j))
      (M (eval h A) (inv (eval h B))) := by
  have P := RationalResidualGrowth0110.nonneg Amass
  have Q := RationalResidualGrowth0110.nonneg Bmass
  have Sp : 0<s^j := by
    induction j with
    | zero => exact (by decide : (0:Int)<1)
    | succ j ih => rw [Int.pow_succ]; exact Int.mul_pos ih S
  let t := M (power (head B) j) (eval h B)
  let r := M (eval h (residual B j A)) (inv t)
  have T : Away (s^j*k) t := productGuard _ _ (Int.le_of_lt Sp)
    (powerGuard _ _ (Int.le_of_lt S) G j) (guardMag (Int.le_of_lt K) D)
  have I := RationalProgram.inv_box (Int.mul_pos Sp K) T
  have V : Bounded ((N^j*L)*(s^j*k)) r :=
    bounded_mul (Int.mul_nonneg (Int.pow_nonneg Q) P) (Int.le_of_lt (Int.mul_pos Sp K))
      (RationalResidualGrowth0110.readGrowth Bmass Amass j H) I
  have pow (i : Nat) : (s*N)^i=s^i*N^i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Int.pow_succ,ih,Int.pow_succ s,Int.pow_succ N]; ac_rfl
  have Eq : (N^j*L)*(s^j*k)=(L*k)*(s*N)^j := by rw [pow]; ac_rfl
  rw [Eq] at V
  exact transport _ _ _ (RationalJetPrefix0055.exactJet B A h j (guardNZ G) (guardNZ D)) _ _
    (ScaledPowerBound0100.scaled h r _ _ j (Int.mul_nonneg (Int.le_of_lt S) Q)
      (Int.mul_nonneg P (Int.le_of_lt K)) C (CoefficientPole.BoundedPoleError0000.boundMag V))


private theorem replace {u v w : Value} {j : Nat} {L U : Int} (E : GeometricNames0100.Error j L u v)
    (A : Same v w) (W : L≤U) : GeometricNames0100.Error j U u w := by
  have S := same_mag (GaugeReplay.carryAdd A (show Same (neg u) (neg u) from rfl))
  change mag (v.v*u.d + -u.v*v.d)*(w.d*u.d) =
    mag (w.v*u.d + -u.v*w.d)*(v.d*u.d) at S
  rw [Int.neg_mul,Int.neg_mul,←Int.sub_eq_add_neg,←Int.sub_eq_add_neg] at S
  unfold GeometricNames0100.Error at *
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos v.pos u.pos)
  rw [Int.mul_assoc,←S]
  calc
    _ = ((2:Int)^j*mag (v.v*u.d-u.v*v.d))*(w.d*u.d) := by ac_rfl
    _ ≤ (L*(u.d*v.d))*(w.d*u.d) := Int.mul_le_mul_of_nonneg_right E (Int.le_of_lt (Int.mul_pos w.pos u.pos))
    _ ≤ (U*(u.d*v.d))*(w.d*u.d) := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right W (Int.le_of_lt (Int.mul_pos u.pos v.pos)))
      (Int.le_of_lt (Int.mul_pos w.pos u.pos))
    _ = _ := by ac_rfl

open NamedLeadingBivariate0010 (suffix)
open SymbolicResidual0015 (disp)
open NamedBivariateGuard0030 (quotient)

theorem engine (p q : Row) (l k : Nat) (a b : Value) :
    ∀ n : Int, 0<n → ∃ r L : Int, 0<r ∧ 0<L ∧
      ∀ (m : Nat) (x y : Value), InWindow x a b → InWindow y a b →
      r*mag (disp x y).v < (disp x y).d →
      Away n (suffix q k x y) → Away n (suffix q k x x) →
      GeometricNames0100.Error m L (eval (disp x y) (jet (slots q k x) (slots p l x) m))
        (quotient (suffix p l) (suffix q k) x y) := by
  intro n P
  obtain ⟨M₀,Q,A⟩ := RationalResidualGrowth0110.uniform (ControlledQuotientJets0050.slotControl (a:=a) (b:=b) p l)
  obtain ⟨N,R,B⟩ := RationalResidualGrowth0110.uniform (ControlledQuotientJets0050.slotControl (a:=a) (b:=b) q k)
  have C := Int.mul_nonneg (by decide : (0:Int)≤2) (Int.mul_nonneg (Int.le_of_lt P) R)
  have C' := Int.mul_nonneg Q (Int.le_of_lt P)
  refine ⟨2*(n*N)+1,M₀*n+1,by omega,by omega,?_⟩
  intro m x y X Y H D G
  let h := disp x y
  have H2 : 2*(n*N)*mag h.v≤h.d := by
    have Z : 0≤mag h.v := Int.ofNat_zero_le _
    change (2*(n*N)+1)*mag h.v < h.d at H
    rw [Int.add_mul,Int.one_mul] at H
    omega
  have H1 : Bounded 1 h := by
    have Z := Int.mul_le_mul_of_nonneg_right (show 1≤2*(n*N)+1 by omega)
      (Int.ofNat_zero_le h.v.natAbs)
    rw [Int.one_mul] at Z
    have W := Int.le_trans Z (Int.le_of_lt H)
    change mag h.v≤h.d at W
    have J : 0≤mag h.v := Int.ofNat_zero_le _
    apply RationalProgram.box.mpr
    rw [Int.one_mul]
    rcases mag_eq h.v with T|T
    · exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.le_of_lt h.pos))
         (show 0≤h.v from T ▸ J),T ▸ W⟩
    · have U : -h.d≤ -mag h.v := Int.neg_le_neg W
      exact ⟨T ▸ U,Int.le_trans (show h.v≤0 from T ▸ Int.neg_nonpos_of_nonneg J)
        (Int.le_of_lt h.pos)⟩
  have Ds := HigherQuotientRemainder0050.evalSlots q k x y
  have As := HigherQuotientRemainder0050.evalSlots p l x y
  have D' := SquarefreeGuardTransfer.same_away P Ds.symm D
  have G' := SquarefreeGuardTransfer.same_away P
    (ControlledQuotientJets0050.denominatorHead q k x).symm G
  have E := bound _ _ h n n N M₀ P P (B x x X X) (A x x X X) G' D' H1 H2 m
  apply replace E _ (by omega)
  apply RationalCancellationRead2330.quotientSame _ _ _ _ (guardNZ D') (guardNZ D)
  exact same_trans (CubicTiltFTC.prod As Ds.symm)
    (by simp [Same,RealLinear.mul,Int.mul_comm])

#print axioms bound
#print axioms engine
end CoefficientPole.RationalGeometricError0110
