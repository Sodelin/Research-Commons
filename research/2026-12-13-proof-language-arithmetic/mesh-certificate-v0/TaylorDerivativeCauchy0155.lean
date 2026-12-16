import TaylorJetDerivative0150
import TaylorDerivativeCoefficientBound0150
import BoundedPoleError0000
set_option autoImplicit false
namespace CoefficientPole.TaylorDerivativeCauchy0155
open ModulusZone (Value)
open MovingWindow (atom Near)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open OrientedCut (neg)
open HigherQuotientRemainder0050 (coefficient head)
open LaurentPrincipalSplit0115 (regularIndex)
open FiniteHornerModulus (eval)
open FiniteHornerDerivative (derivative scale weighted)
open TaylorJetDerivative0150 (tailFactor derivativeJet derivativeTail)
open RationalShiftFactor0000 (power)
open SquarefreeGuardTransfer (mag same_mag)
open RationalResidualGrowth0110 (Mass nonneg)
open RationalProgram (Away)
open GeometricNames0100 (Error)
local notation "M" => RealLinear.mul

private def dyad (m : Nat) (L : Int) (v : Value) : Prop := (2:Int)^m*mag v.v≤L*v.d

private theorem sumBound {m : Nat} {L K : Int} {u v : Value}
    (U : dyad m L u) (V : dyad m K v) : dyad m (L+K) (add u v) := by
  have P : 0≤(2:Int)^m := Int.pow_nonneg (by decide)
  have H : mag (u.v*v.d+v.v*u.d)≤mag (u.v*v.d)+mag (v.v*u.d) :=
    Int.ofNat_le.mpr (Int.natAbs_add_le _ _)
  have T := Int.mul_le_mul_of_nonneg_left H P
  rw [Int.mul_add,ScaledPowerBound0100.magMul,ScaledPowerBound0100.magMul] at T
  have S : mag u.d=u.d := Int.natAbs_of_nonneg (Int.le_of_lt u.pos)
  have R : mag v.d=v.d := Int.natAbs_of_nonneg (Int.le_of_lt v.pos)
  rw [S,R,←Int.mul_assoc,←Int.mul_assoc] at T
  have A := Int.mul_le_mul_of_nonneg_right U (Int.le_of_lt v.pos)
  have B := Int.mul_le_mul_of_nonneg_right V (Int.le_of_lt u.pos)
  change _≤(L+K)*(u.d*v.d)
  rw [Int.add_mul]
  exact Int.le_trans T (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using Int.add_le_add A B)

private theorem halve {m : Nat} {L : Int} {v : Value} (V : dyad (m+1) (2*L) v) :
    dyad m L v := by
  unfold dyad at V ⊢
  rw [Int.pow_succ] at V
  have E : (2:Int)^m*2*mag v.v=2*((2:Int)^m*mag v.v) := by ac_rfl
  rw [E,Int.mul_assoc] at V
  omega

private def term (B A : List Value) (h : Value) (m : Nat) : Value :=
  M (power h m) (scale (m+1) (coefficient B A (m+1)))

private def tail (B A : List Value) (h : Value) : Nat → Nat → Value
  | _,0 => atom 0
  | m,j+1 => add (term B A h m) (tail B A h (m+1) j)

private theorem termBound (B A : List Value) {s N L : Int} (S : 0<s)
    (G : Away s (head B)) (P : Mass B N) (Q : Mass A L) (h : Value)
    (HC : 4*(N*s)*mag h.v≤h.d) (m : Nat) :
    dyad m (L*s*(N*s)) (term B A h m) :=
  ScaledWeightedDecay0150.weighted h _ (N*s) (L*s*(N*s)) m
    (Int.mul_nonneg (nonneg P) (Int.le_of_lt S))
    (Int.mul_nonneg (Int.mul_nonneg (nonneg Q) (Int.le_of_lt S))
      (Int.mul_nonneg (nonneg P) (Int.le_of_lt S))) HC
    (BoundedPoleError0000.boundMag (TaylorDerivativeCoefficientBound0150.weightedCoefficientBound B A S G P Q m))

private theorem tailBound (B A : List Value) {s N L : Int} (S : 0<s)
    (G : Away s (head B)) (P : Mass B N) (Q : Mass A L) (h : Value)
    (HC : 4*(N*s)*mag h.v≤h.d) (m j : Nat) :
    dyad m (2*(L*s*(N*s))) (tail B A h m j) := by
  induction j generalizing m with
  | zero =>
    have Z := Int.mul_nonneg (Int.mul_nonneg (nonneg Q) (Int.le_of_lt S))
      (Int.mul_nonneg (nonneg P) (Int.le_of_lt S))
    change (2:Int)^m*0≤2*(L*s*(N*s))*1
    rw [Int.mul_zero,Int.mul_one]
    omega
  | succ j I =>
    have T := sumBound (termBound B A S G P Q h HC m) (halve (I (m+1)))
    simpa only [show (L*s*(N*s))+(L*s*(N*s))=2*(L*s*(N*s)) by omega] using T

private theorem addAssoc (u v w : Value) : Same (add (add u v) w) (add u (add v w)) := by
  simp only [Same,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.mul_assoc,
    Int.mul_comm,Int.mul_left_comm,Int.add_assoc,Int.add_comm,Int.add_left_comm]

private theorem single (B A : List Value) (h : Value) (m : Nat) :
    Same (eval h (derivativeJet B A (m+1)))
      (add (eval h (derivativeJet B A m)) (term B A h m)) := by
  rw [←TaylorJetDerivative0150.coefficientwise]
  refine same_trans (tailFactor B A h m 1) (carryAdd rfl (prod rfl ?_))
  have E := regularIndex B A (m+1) 1 0 (by decide)
  let U := RationalJetPrefix0055.offsetJet B 1
    (HigherQuotientRemainder0050.residual B (m+1) A) (m+1)
  change U[0]?=some (coefficient B A (m+1+0)) at E
  rw [Nat.add_zero] at E
  have F : U=[coefficient B A (m+1)] := by
    have T : U.length=1 := rfl
    cases V : U with
    | nil => rw [V] at E; contradiction
    | cons c cs =>
      rw [V] at E T
      have J : cs.length=0 := by simp only [List.length_cons] at T; omega
      rw [List.length_eq_zero_iff.mp J]
      exact congrArg (fun x => [x]) (Option.some.inj E)
  change Same (eval h (weighted (m+1) U)) (scale (m+1) (coefficient B A (m+1)))
  rw [F]
  simp [eval,weighted,Same,add,AdjacentSplice.plus,RealLinear.mul,atom,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]

private theorem sumExact (B A : List Value) (h : Value) (m j : Nat) :
    Same (eval h (derivativeJet B A (m+j)))
      (add (eval h (derivativeJet B A m)) (tail B A h m j)) := by
  induction j generalizing m with
  | zero => simp [tail,Same,add,AdjacentSplice.plus,atom,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  | succ j I =>
    rw [show m+(j+1)=m+1+j by omega]
    exact same_trans (I (m+1)) (same_trans (carryAdd (single B A h m) rfl) (addAssoc ..))

theorem error (B A : List Value) {s N L : Int} (S : 0<s)
    (G : Away s (head B)) (P : Mass B N) (Q : Mass A L) (h : Value)
    (HC : 4*(N*s)*mag h.v≤h.d) (m j : Nat) :
    Error m (2*(L*s*(N*s))) (eval h (derivativeJet B A m)) (eval h (derivativeJet B A (m+j))) := by
  let u := eval h (derivativeJet B A m)
  let v := eval h (derivativeJet B A (m+j))
  let e := tail B A h m j
  have T : Same (add v (neg u)) e := by
    refine same_trans (carryAdd (sumExact B A h m j) rfl) ?_
    change Same (add (add u e) (neg u)) e
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have E := same_mag T
  change mag (v.v*u.d + -u.v*v.d)*e.d = mag e.v*(v.d*u.d) at E
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm v.d u.d] at E
  unfold Error
  apply Int.le_of_mul_le_mul_right _ e.pos
  rw [Int.mul_assoc,E]
  have W := Int.mul_le_mul_of_nonneg_right (tailBound B A S G P Q h HC m j) (Int.le_of_lt (Int.mul_pos u.pos v.pos))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using W

#print axioms error
/-- For each requested precision one cutoff works for every displacement
    satisfying the quarter contraction and every pair of nested truncations. -/
theorem uniform (B A : List Value) {s N L : Int} (S : 0<s)
    (G : Away s (head B)) (P : Mass B N) (Q : Mass A L) {j : Int} (J : 0<j) :
    ∃ cut : Nat, ∀ m n : Nat, cut≤m → m≤n → ∀ h : Value,
      4*(N*s)*mag h.v≤h.d →
      Near j (eval h (derivativeJet B A m)) (eval h (derivativeJet B A n)) := by
  let T := 2*(L*s*(N*s))
  have T0 : 0≤T := Int.mul_nonneg (by decide)
    (Int.mul_nonneg (Int.mul_nonneg (nonneg Q) (Int.le_of_lt S))
      (Int.mul_nonneg (nonneg P) (Int.le_of_lt S)))
  obtain ⟨cut,U⟩ := GeometricNames0100.eventualScale J (show 0<T+1 by omega)
  refine ⟨cut,fun m n CM MN h HC => GeometricNames0100.closePair J (U m CM) ?_⟩
  have E := error B A S G P Q h HC m (n-m)
  rw [Nat.add_sub_of_le MN] at E
  let u := eval h (derivativeJet B A m)
  let v := eval h (derivativeJet B A n)
  exact Int.le_trans E (Int.mul_le_mul_of_nonneg_right (by omega : T≤T+1)
    (Int.le_of_lt (Int.mul_pos u.pos v.pos)))

#print axioms uniform
end CoefficientPole.TaylorDerivativeCauchy0155
