import IntegerResidualGrowth0100
import ScaledPowerBound0100
set_option autoImplicit false
namespace CoefficientPole.IntegerTaylorDecay0100
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open MasonGuardRational (E)
open FiniteSingularPart0000 (head compute)
open IntegerResidualGrowth0100 (norm)
open FiniteIntervalBounds (Bounded bounded_mul)
open RationalShiftFactor0000 (power)
open SquarefreeGuardTransfer (mag)
open RationalProgram (Away inv)
open EndpointMotion (add)
open OrientedCut (neg)
local notation "M" => RealLinear.mul

def approx (B A : List Int) (j : Nat) (h : Value) : Value :=
  M (E h (compute B j A).1) (inv (power (atom (head B)) j))

private theorem intStock {b : Int} (B : b≠0) (j : Nat) : Away 1 (power (atom b) j) := by
  have D (k : Nat) : (power (atom b) k).d=1 := by
    induction k with
    | zero => rfl
    | succ k I => change 1*(power (atom b) k).d=1; rw [Int.one_mul,I]
  have P := RationalJetRemainder0055.powerNonzero (atom b) B j
  exact (SquarefreeGuardTransfer.away_mag (by decide : (0:Int)<1)).mpr (by
    rw [D,Int.one_mul]
    exact Int.ofNat_le.mpr (Int.natAbs_pos.mpr P))

theorem error (B A : List Int) (h : Value) (j : Nat) (B0 : head B≠0) {k : Int}
    (K : 0<k) (G : Away k (E h B)) (HU : Bounded 1 h) (H : 2*Int.ofNat (norm B)*mag h.v≤h.d) :
    GeometricNames0100.Error j (k*Int.ofNat (norm A)) (approx B A j h) (M (E h A) (inv (E h B))) := by
  let b := E h B
  let s := power (atom (head B)) j
  let u := approx B A j h
  let v := M (E h A) (inv b)
  let r := M (E h (compute B j A).2) (inv (M s b))
  let d := power h j
  let L := k*Int.ofNat (norm A)
  have P : b.v≠0 := by
    intro Z
    have W := (SquarefreeGuardTransfer.away_mag K).mp G
    change b.d≤k*mag b.v at W
    simp [Z,mag] at W
    exact Int.not_le_of_gt b.pos W
  have S := RationalJetRemainder0055.powerNonzero (atom (head B)) B0 j
  have ST : Away k (M s b) := by
    simpa only [Int.one_mul] using (SquarefreeGuardTransfer.away_product
      (by decide : (0:Int)<1) K (intStock B0 j) G)
  have R := BoundedPoleError0000.boundMag (bounded_mul (Int.ofNat_zero_le _) (Int.le_of_lt K)
    (IntegerResidualGrowth0100.readGrowth B A j h HU) (RationalProgram.inv_box K ST))
  have F : Int.ofNat (norm B ^ j * norm A)*k=L*(Int.ofNat (norm B))^j := by
    have I (c j : Nat) : Int.ofNat (c^j)=(Int.ofNat c)^j := by
      induction j with
      | zero => rfl
      | succ j H =>
        rw [Nat.pow_succ,Int.pow_succ]
        exact (Int.ofNat_mul (c^j) c).trans (congrArg (· * Int.ofNat c) H)
    rw [show Int.ofNat (norm B ^ j * norm A)=Int.ofNat (norm B ^ j)*Int.ofNat (norm A) from Int.ofNat_mul _ _,I]
    unfold L
    ac_rfl
  change mag r.v≤(Int.ofNat (norm B ^ j * norm A)*k)*r.d at R
  rw [F] at R
  have U := ScaledPowerBound0100.scaled h r (Int.ofNat (norm B)) L j (Int.ofNat_zero_le _)
     (Int.mul_nonneg (Int.le_of_lt K) (Int.ofNat_zero_le _)) H R
  have D0 := IntegerJetRationalRead0050.quotientCertificate B A j h P
  have SP (i : Nat) : power (atom (head B)) i = atom (head B^i) := by
    induction i with
    | zero => rfl
    | succ i IH =>
      change M (atom (head B)) (power (atom (head B)) i) = atom (head B^(i+1))
      rw [IH,Int.pow_succ]
      simp [MovingWindow.atom,RealLinear.mul,Int.mul_comm]
  have D := same_trans (prod (show Same s (atom (head B^j)) from by rw [show s = atom (head B^j) from SP j]; rfl) rfl) D0
  have cancel (x : Value) : Same (M (M s x) (inv s)) x := CancelledHoleAudit2325.cancel_mul_inv s x S
  have Y : Same v (add u (M d r)) := by
    have E1 : Same (M (M s v) (inv s)) (M (add (E h (compute B j A).1)
         (M d (M (E h (compute B j A).2) (inv b)))) (inv s)) := prod D rfl
    have E2 : Same (M (add (E h (compute B j A).1) (M d (M (E h (compute B j A).2) (inv b)))) (inv s))
      (add u (M d (M (M (E h (compute B j A).2) (inv b)) (inv s)))) := by
      simp [u,approx,s,Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_mul,Int.mul_add]
    have E3 : Same (M (M (E h (compute B j A).2) (inv b)) (inv s)) r := by
      have C : Same (M s (M (M (E h (compute B j A).2) (inv b)) (inv s)))
          (M (E h (compute B j A).2) (inv b)) := by
        have J : Same (M s (M (M (E h (compute B j A).2) (inv b)) (inv s)))
          (M (M s (M (E h (compute B j A).2) (inv b))) (inv s)) := by simp [Same,RealLinear.mul,Int.mul_assoc]
        exact same_trans J (cancel _)
      have C' : Same (M (M s b) (M (M (E h (compute B j A).2) (inv b)) (inv s))) (E h (compute B j A).2) := by
        have J : Same (M (M s b) (M (M (E h (compute B j A).2) (inv b)) (inv s)))
          (M (M b (M s (M (M (E h (compute B j A).2) (inv b)) (inv s)))) (atom 1)) := by
          simp [Same,RealLinear.mul,atom,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
        exact same_trans J (same_trans (prod (prod rfl C) rfl)
          (same_trans (prod
            (same_trans (show Same (M b (M (E h (compute B j A).snd) (inv b)))
              (M (M b (E h (compute B j A).snd)) (inv b)) by simp [Same,RealLinear.mul,Int.mul_assoc])
              (CancelledHoleAudit2325.cancel_mul_inv b _ P)) rfl) (by simp [Same,RealLinear.mul,atom])))
      have C'' : Same (M (M (M s b) (M (M (E h (compute B j A).2) (inv b)) (inv s))) (inv (M s b)))
          (M (E h (compute B j A).2) (inv (M s b))) := prod C' rfl
      exact same_trans (CancelledHoleAudit2325.cancel_mul_inv (M s b) _ (Int.mul_ne_zero S P)).symm C''
    exact same_trans (cancel v).symm (same_trans E1 (same_trans E2 (GaugeReplay.carryAdd rfl (prod rfl E3))))
  have Eq : Same (add v (neg u)) (M d r) := by
    exact same_trans (GaugeReplay.carryAdd Y rfl)
      (by simp only [Same,add,neg,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]; omega)
  have C := SquarefreeGuardTransfer.same_mag Eq
  change mag (v.v*u.d + -u.v*v.d)*(M d r).d=mag (M d r).v*(v.d*u.d) at C
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm v.d u.d] at C
  unfold GeometricNames0100.Error
  change (2:Int)^j*mag (v.v*u.d-u.v*v.d)≤L*(u.d*v.d)
  apply Int.le_of_mul_le_mul_right _ (M d r).pos
  rw [Int.mul_assoc,C]
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using
    (Int.mul_le_mul_of_nonneg_right U (Int.le_of_lt (Int.mul_pos u.pos v.pos)))

theorem converge (B A : List Int) (h : Value) (B0 : head B≠0) {k : Int}
    (K : 0<k) (G : Away k (E h B)) (HU : Bounded 1 h)
    (H : 2*Int.ofNat (norm B)*mag h.v≤h.d) (j : Int) (J : 0<j) :
    ∃ n : Nat, ∀ m, n≤m → MovingWindow.Near j (approx B A m h) (M (E h A) (inv (E h B))) := by
  let L := k*Int.ofNat (norm A)
  have P : 0<L+1 := Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.le_of_lt K) (Int.ofNat_zero_le _)) (by decide)
  obtain ⟨n,T⟩ := GeometricNames0100.eventualScale J P
  refine ⟨n,fun m ML => GeometricNames0100.closePair J (T m ML) ?_⟩
  have E := error B A h m B0 K G HU H
  exact Int.le_trans E (Int.mul_le_mul_of_nonneg_right (by omega : L≤L+1)
    (Int.le_of_lt (Int.mul_pos (approx B A m h).pos (RealLinear.mul (MasonGuardRational.E h A) (RationalProgram.inv (MasonGuardRational.E h B))).pos)))

#print axioms converge
#print axioms error
end CoefficientPole.IntegerTaylorDecay0100
