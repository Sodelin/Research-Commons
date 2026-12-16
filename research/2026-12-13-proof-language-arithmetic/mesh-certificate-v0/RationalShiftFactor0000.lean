import HornerRecentering1130
import MasonGuardPacket1915
set_option autoImplicit false
namespace CoefficientPole.RationalShiftFactor0000
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open FiniteHornerModulus (eval)
open FormalMultiplicityOrigin1125 (Zero ExactOrder)
open HornerRecentering1130 (recenter)
open EndpointMotion (add)
open MovingWindow (atom)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)

theorem zeroCode (c : Value) : Zero c ↔ c.v=0 := by
  simp [FormalMultiplicityOrigin1125.Zero,Same,atom]

def scan : List Value → Option Nat
  | [] => none
  | c::cs => if c.v=0 then (scan cs).map Nat.succ else some 0

theorem scan_exact (cs : List Value) (n : Nat) :
    scan cs = some n ↔ ExactOrder n cs := by
  induction cs generalizing n with
  | nil =>
    cases n <;> exact ⟨fun H => Option.noConfusion H, fun H => False.elim H⟩
  | cons c cs ih =>
    change (if c.v=0 then (scan cs).map Nat.succ else some 0)=some n ↔ _
    by_cases Z : c.v=0
    · rw [if_pos Z]
      cases n with
      | zero =>
        constructor
        · cases scan cs with
          | none => intro H; exact Option.noConfusion H
          | some m =>
            intro H
            exact False.elim (Nat.noConfusion (Option.some.inj H))
        · intro H
          exact False.elim (H ((zeroCode c).mpr Z))
      | succ n =>
        constructor
        · intro M
          refine ⟨(zeroCode c).mpr Z,(ih n).mp ?_⟩
          cases J : scan cs with
          | none => exact False.elim (Option.noConfusion (J ▸ M))
          | some j =>
            rw [J] at M
            have E : some (j+1) = some (n+1) := M
            exact congrArg some (Nat.succ.inj (Option.some.inj E))
        · intro H
          rw [(ih n).mpr H.2]
          rfl
    · rw [if_neg Z]
      cases n with
      | zero => exact ⟨fun _ H => Z ((zeroCode c).mp H),fun _ => rfl⟩
      | succ n =>
        exact ⟨fun H => False.elim (Nat.noConfusion (Option.some.inj H)),
          fun H => False.elim (Z ((zeroCode c).mp H.1))⟩

theorem origin_live (cs : List Value) (n : Nat) (H : ExactOrder n cs) :
    ¬Zero (eval (atom 0) (cs.drop n)) := by
  induction n generalizing cs with
  | zero =>
    cases cs with
    | nil => exact False.elim H
    | cons c cs => exact fun E => H (same_trans (FormalMultiplicityOrigin1125.eval_origin c cs).symm E)
  | succ n ih =>
    cases cs with
    | nil => exact False.elim H
    | cons c cs => exact ih cs H.2

def power (h : Value) : Nat → Value
  | 0 => atom 1
  | n+1 => RealLinear.mul h (power h n)

private theorem unit (x : Value) : Same (RealLinear.mul (atom 1) x) x := by
  simp [Same,RealLinear.mul,atom]

private theorem addZero {x c : Value} (C : Zero c) : Same (add x c) x := by
  have E := carryAdd (show Same x x from rfl) C
  exact same_trans E (by simp [Same,add,AdjacentSplice.plus,atom])

private theorem mulAssoc (x y z : Value) : Same (RealLinear.mul x (RealLinear.mul y z)) (RealLinear.mul (RealLinear.mul x y) z) := by
  simp [Same,RealLinear.mul,Int.mul_assoc]

/-- Structural prefix removal, not a series estimate. Every removed
    zero slot is accounted for by exactly one displayed factor of h. -/
theorem factor (cs : List Value) (n : Nat) (H : ExactOrder n cs) (h : Value) :
    Same (eval h cs) (RealLinear.mul (power h n) (eval h (cs.drop n))) := by
  induction n generalizing cs with
  | zero => exact (unit (eval h cs)).symm
  | succ n ih =>
    cases cs with
    | nil => exact False.elim H
    | cons c cs =>
      exact same_trans (addZero H.1) (same_trans (prod rfl (ih cs H.2)) (mulAssoc ..))

def shifted (p : Row) (r : Value) : List Value := recenter r (MasonGuardPacket.coefficients p)

def order (p : Row) (r : Value) : Option Nat := scan (shifted p r)

def quotient (p : Row) (r : Value) (n : Nat) : List Value := (shifted p r).drop n

theorem origin_nonzero (p : Row) (r : Value) (n : Nat) (N : order p r = some n) :
    (eval (atom 0) (quotient p r n)).v ≠ 0 :=
  fun Z => origin_live _ _ ((scan_exact _ _).mp N) ((zeroCode _).mpr Z)

theorem exact_read (p : Row) (r h : Value) (n : Nat) (N : order p r=some n) :
    Same (read p (add r h)) (RealLinear.mul (power h n) (eval h (quotient p r n))) :=
  same_trans (MasonGuardPacket.readPacket p (add r h)).symm
    (same_trans (HornerRecentering1130.exact_eval r h _).symm
      (factor _ _ ((scan_exact _ _).mp N) h))

theorem fail_eval (cs : List Value) (N : scan cs=none) (h : Value) :
    Zero (eval h cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases Z : c.v=0
    · have A : scan cs=none := by
        unfold scan at N
        rw [if_pos Z] at N
        cases E : scan cs with
        | none => rfl
        | some i => rw [E] at N; exact False.elim (Option.noConfusion N)
      exact same_trans (addZero ((zeroCode c).mpr Z))
        (same_trans (prod rfl (ih A)) (by simp [Same,RealLinear.mul,atom]))
    · unfold scan at N
      rw [if_neg Z] at N
      exact False.elim (Option.noConfusion N)

private theorem offset (r x : Value) : Same (add r (add x (OrientedCut.neg r))) x := by
  simp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,Int.mul_add,Int.add_mul,
    Int.mul_neg,Int.neg_mul,Int.mul_assoc]
  have E : r.v*(x.d*(r.d*x.d))=x.d*(r.d*(r.v*x.d)) := by ac_rfl
  rw [E]
  rw [Int.add_comm (x.d*(r.d*(r.v*x.d))),Int.add_assoc,Int.add_left_neg,Int.add_zero]
  ac_rfl

private theorem readInt (p : Row) (x : Int) :
    Same (read p (atom x)) (MasonGuardEval.intRead p x) := by
  have E (cs : List Int) :
      Same (MasonGuardRational.E (atom x) cs) (atom (IntegerSynthetic.eval x cs)) := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have A := carryAdd (prod (x:=atom x) rfl ih) (show Same (atom c) (atom c) from rfl)
      exact same_trans A (by simp [Same,add,AdjacentSplice.plus,RealLinear.mul,atom,IntegerSynthetic.eval,Int.add_comm])
  exact same_trans (prod (x:=MasonGuardPacket.inverseStock p) rfl (E p.num))
    (by simp [Same,RealLinear.mul,MasonGuardPacket.inverseStock,MasonGuardEval.intRead,atom,Int.mul_comm])

theorem complete (p : Row) (P : IntegerPseudoEuclid.Live p.num) (r : Value) :
    ∃ n, order p r=some n := by
  cases T : order p r with
  | some n => exact ⟨n,rfl⟩
  | none =>
    have Z (x : Int) : IntegerSynthetic.eval x p.num=0 := by
      let h := add (atom x) (OrientedCut.neg r)
      have A := HornerRecentering1130.exact_eval r h (MasonGuardPacket.coefficients p)
      have B := HornerRecentering1130.eval_respects (offset r (atom x)) (MasonGuardPacket.coefficients p)
      have E := same_trans A (same_trans B
        (same_trans (MasonGuardPacket.readPacket p (atom x)) (readInt p x)))
      have F := (zeroCode _).mp (same_trans E.symm (fail_eval _ T h))
      change IntegerSynthetic.eval x p.num * p.den = 0 at F
      by_cases H : IntegerSynthetic.eval x p.num = 0
      · exact H
      · exact False.elim (IntegerVanishing.product_nonzero H p.live F)
    obtain ⟨i,I⟩ := P
    exact False.elim (I (IntegerEvaluationWitness.consecutive_zero p.num 0 (fun j _ => Z j) i))

#print axioms complete
#print axioms scan_exact
#print axioms factor
#print axioms origin_nonzero
#print axioms exact_read
end CoefficientPole.RationalShiftFactor0000
