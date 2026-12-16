import IntegerJetRationalRead0050
set_option autoImplicit false
namespace CoefficientPole.IntegerResidualGrowth0100
open IntegerRowArithmetic (plus scale)
open FiniteSingularPart0000 (head step compute)
open ListDegree (coefficients)
open MovingWindow (atom)
open MasonGuardRational (E)
open ModulusZone (Value)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open FiniteHornerModulus (eval)

def norm : List Int → Nat
  | [] => 0
  | c::cs => c.natAbs + norm cs

private theorem normScale (a : Int) (p : List Int) : norm (scale a p)=a.natAbs*norm p := by
  induction p with
  | nil => simp [norm,scale]
  | cons c cs ih => simp [norm,scale,Int.natAbs_mul,ih,Nat.mul_add]

private theorem normAdd (p q : List Int) : norm (plus p q) ≤ norm p+norm q := by
  induction p generalizing q with
  | nil => simp [norm,plus]
  | cons c cs ih =>
    cases q with
    | nil => simp [norm,plus]
    | cons d ds =>
      have A := Int.natAbs_add_le c d
      have B := ih ds
      change (c+d).natAbs+norm (plus cs ds)≤c.natAbs+norm cs+(d.natAbs+norm ds)
      omega

private theorem split (p : List Int) : norm p = (head p).natAbs + norm p.tail := by
  cases p <;> rfl

private theorem stepTail (B A : List Int) : step B A =
    plus (scale (head B) A.tail) (scale (-head A) B.tail) := by
  have E : ∀ f : List Int, plus f [] = f := by intro f; cases f <;> rfl
  cases B <;> cases A <;> simp [step,plus,scale,E]

theorem single (B A : List Int) : norm (step B A) ≤ norm B * norm A := by
  rw [stepTail]
  have H := normAdd (scale (head B) A.tail) (scale (-head A) B.tail)
  rw [normScale,normScale,Int.natAbs_neg] at H
  calc
    _ ≤ (head B).natAbs*norm A.tail + (head A).natAbs*norm B.tail := H
    _ ≤ (norm B)*norm A.tail + (norm B)*(head A).natAbs := by
      rw [Nat.mul_comm (norm B) (head A).natAbs]
      exact Nat.add_le_add
        (Nat.mul_le_mul_right _ (by rw [split B]; exact Nat.le_add_right ..))
        (Nat.mul_le_mul_left _ (by rw [split B]; exact Nat.le_add_left ..))
    _ = norm B * norm A := by rw [←Nat.mul_add,split A]; congr 1; exact Nat.add_comm .. 

/-- The compiled cleared residual has coefficient mass at most one
    denominator coefficient norm per recursion step. No guard is needed. -/
theorem growth (B A : List Int) (j : Nat) : norm (compute B j A).2 ≤ norm B ^ j * norm A := by
  induction j generalizing A with
  | zero => simp [compute]
  | succ j ih =>
    change norm (compute B j (step B A)).2 ≤ _
    calc
      _ ≤ norm B ^ j * norm (step B A) := ih _
      _ ≤ norm B ^ j * (norm B * norm A) := Nat.mul_le_mul_left _ (single B A)
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

private theorem atomBound (c : Int) : Bounded (Int.ofNat c.natAbs) (atom c) := by
  change -(Int.ofNat c.natAbs)*1≤c*1 ∧ c*1≤Int.ofNat c.natAbs*1
  have H := Int.natAbs_eq c
  simp only [Int.mul_one]
  have N := Int.ofNat_zero_le c.natAbs
  let n := Int.ofNat c.natAbs
  change -n ≤ c ∧ c ≤ n
  change 0≤n at N
  have O : -n≤n := by omega
  rcases H with H|H
  · change c=n at H
    exact ⟨Eq.mp (congrArg (fun z : Int => -n≤z) H.symm) O, Eq.mp (congrArg (fun z : Int => z≤n) H.symm) (Int.le_refl _)⟩
  · change c = -n at H
    exact ⟨Eq.mp (congrArg (fun z : Int => -n≤z) H.symm) (Int.le_refl _), Eq.mp (congrArg (fun z : Int => z≤n) H.symm) O⟩

theorem onUnit (p : List Int) (h : Value) (H : Bounded 1 h) :
    Bounded (Int.ofNat (norm p)) (E h p) := by
  induction p with
  | nil => exact (atomBound 0)
  | cons c cs ih =>
    have S := bounded_add (bounded_mul (by decide : (0:Int)≤1)
      (Int.ofNat_zero_le (norm cs)) H ih) (atomBound c)
    simpa only [norm,Int.ofNat_add,Int.one_mul,Int.add_comm] using S

private theorem weaken {r s : Int} (L : r≤s) (v : Value) (T : Bounded r v) : Bounded s v := by
  obtain ⟨A,B⟩ := T
  change (-r)*v.d≤v.v*1 at A
  change v.v*1≤r*v.d at B
  change (-s)*v.d≤v.v*1 ∧ v.v*1≤s*v.d
  have P := Int.le_of_lt v.pos
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) P) A,
    Int.le_trans B (Int.mul_le_mul_of_nonneg_right L P)⟩

theorem readGrowth (B A : List Int) (j : Nat) (h : Value) (H : Bounded 1 h) :
    Bounded (Int.ofNat (norm B ^ j * norm A)) (E h (compute B j A).2) :=
  weaken (Int.ofNat_le.mpr (growth B A j)) _ (onUnit _ h H)

#print axioms single
#print axioms growth
#print axioms readGrowth
end CoefficientPole.IntegerResidualGrowth0100
