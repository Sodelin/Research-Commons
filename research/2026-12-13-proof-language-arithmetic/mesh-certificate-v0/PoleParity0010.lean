import CertifiedPoleSides0010
set_option autoImplicit false
namespace CoefficientPole.PoleParity0010
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RationalShiftFactor0000 (power)
open MasonGuardRational (read)

theorem numeratorPower (h : Value) (n : Nat) : (power h n).v=h.v^n := by
  induction n with
  | zero => rfl
  | succ n I =>
    change h.v*(power h n).v=h.v^(n+1)
    rw [I,Int.pow_succ,Int.mul_comm]

private theorem powPositive {v : Int} (V : 0<v) (n : Nat) : 0<v^n := by
  induction n with
  | zero => change (0:Int)<1; decide
  | succ n N => rw [Int.pow_succ]; exact Int.mul_pos N V

private theorem powPlus (x : Int) (m n : Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n I =>
    change x^(m+n+1)=x^m*x^(n+1)
    rw [Int.pow_succ,I,Int.pow_succ,Int.mul_assoc]

theorem positiveEven {h : Value} (H : h.v≠0) (n : Nat) : 0<(power h (n+n)).v := by
  rw [numeratorPower,powPlus]
  have V : h.v^n≠0 := by
    induction n with
    | zero => change (1:Int)≠0; decide
    | succ n I => rw [Int.pow_succ]; exact Int.mul_ne_zero I H
  rcases Int.lt_or_gt_of_ne V with A|A
  · exact Int.mul_pos_of_neg_of_neg A A
  · exact Int.mul_pos A A

theorem negativeOdd {h : Value} (H : h.v<0) (n : Nat) : (power h (n+n+1)).v<0 := by
  rw [numeratorPower,Int.pow_succ]
  have E := positiveEven (Int.ne_of_lt H) n
  rw [numeratorPower] at E
  exact Int.mul_neg_of_pos_of_neg E H

def original (p q : Row) (r h : Value) :=
  RealLinear.mul (read p (EndpointMotion.add r h)) (RationalProgram.inv (read q (EndpointMotion.add r h)))

private theorem positiveFactor {u v : Int} (U : 0<u) :
    (0<u*v ↔ 0<v) ∧ (u*v<0 ↔ v<0) := by
  constructor
  · exact ⟨SignedOrderCore.reflectPos U,Int.mul_pos U⟩
  · constructor
    · intro H
      have T : u*v<u*0 := by simpa only [Int.mul_zero] using H
      exact SignedOrderCore.ltUnscale U T
    · exact Int.mul_neg_of_pos_of_neg U

private theorem negativeFactor {u v : Int} (U : u<0) :
    (0<u*v ↔ v<0) ∧ (u*v<0 ↔ 0<v) := by
  have P := positiveFactor (u:= -u) (v:=v) (Int.neg_pos_of_neg U)
  rw [Int.neg_mul] at P
  constructor
  · exact ⟨fun H => P.2.mp (by omega),fun H => by have T := P.2.mpr H; omega⟩
  · exact ⟨fun H => P.1.mp (by omega),fun H => by have T := P.1.mpr H; omega⟩

theorem sameSigns {p q : Row} {r h c : Value} {n : Nat}
    (P : 0<(power h n).v) (H : PoleRateSign0010.Compare (CertifiedPoleSides0010.normalized p q r n h) c) :
    (0<(original p q r h).v ↔ 0<c.v) ∧ ((original p q r h).v<0 ↔ c.v<0) :=
  ⟨(positiveFactor P).1.symm.trans H.1,(positiveFactor P).2.symm.trans H.2.1⟩

theorem oppositeSigns {p q : Row} {r h c : Value} {n : Nat}
    (P : (power h n).v<0) (H : PoleRateSign0010.Compare (CertifiedPoleSides0010.normalized p q r n h) c) :
    (0<(original p q r h).v ↔ c.v<0) ∧ ((original p q r h).v<0 ↔ 0<c.v) :=
  ⟨(negativeFactor P).2.symm.trans H.2.1,(negativeFactor P).1.symm.trans H.1⟩

theorem sideSamples (p q : Row) (r : Value) (n : Nat)
    (N : RationalShiftFactor0000.order q r=some n) (P : (read p r).v≠0)
    {j : Int} (J : 0<j) :
    let c := CertifiedPoleSides0010.coefficient p q r n
    (∃ h, h.v<0 ∧ j*SquarefreeGuardTransfer.mag h.v<h.d ∧
      (∀ k, n=k+k → ((0<(original p q r h).v ↔ 0<c.v) ∧
        ((original p q r h).v<0 ↔ c.v<0))) ∧
      (∀ k, n=k+k+1 → ((0<(original p q r h).v ↔ c.v<0) ∧
        ((original p q r h).v<0 ↔ 0<c.v)))) ∧
    (∃ h, 0<h.v ∧ j*SquarefreeGuardTransfer.mag h.v<h.d ∧
      (0<(original p q r h).v ↔ 0<c.v) ∧ ((original p q r h).v<0 ↔ c.v<0)) := by
  obtain ⟨⟨x,Hx,Bx,Cx⟩,⟨y,Hy,By,Cy⟩⟩ := CertifiedPoleSides0010.atEveryPrecision p q r n N P J
  refine ⟨⟨x,Hx,Bx,fun k E => ?_,fun k E => ?_⟩,⟨y,Hy,By,sameSigns ?_ Cy⟩⟩
  · exact sameSigns (E.symm ▸ positiveEven (Int.ne_of_lt Hx) k) Cx
  · exact oppositeSigns (E.symm ▸ negativeOdd Hx k) Cx
  · rw [numeratorPower]
    exact powPositive Hy n

#print axioms sideSamples
#print axioms positiveEven
#print axioms negativeOdd
#print axioms sameSigns
#print axioms oppositeSigns
end CoefficientPole.PoleParity0010
