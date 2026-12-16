import RationalResidualGrowth0110
import FiniteHornerDerivative
set_option autoImplicit false
namespace CoefficientPole.ResidualDerivativeMass0200
open ModulusZone (Value)
open MovingWindow (atom)
open FiniteIntervalBounds (Bounded bounded_mul)
open FiniteHornerModulus (eval)
open FiniteHornerDerivative (weighted derivative scale)
open PolynomialIntegralScalar (coefficients)
open PolynomialIntegralLinearity (merge)
open HigherQuotientRemainder0050 (step residual)
open RationalResidualGrowth0110 (Mass nonneg onUnit growth)

private theorem mergeLength (A B : List Value) : (merge A B).length=max A.length B.length := by
  induction A generalizing B with
  | nil => simp [merge]
  | cons a t ih =>
    cases B with
    | nil => simp [merge]
    | cons b u =>
      simp only [merge,List.length_cons,ih]
      omega

private theorem tailLength (A : List Value) : A.tail.length=A.length-1 := by cases A <;> rfl

theorem stepLength (B A : List Value) :
    (step B A).length=max (A.length-1) (B.length-1) := by
  unfold step coefficients
  rw [mergeLength,List.length_map,List.length_map,tailLength,tailLength]

/-- The exact degree budget. The fixed denominator may contribute its
    tail repeatedly, but no new high position can appear. -/
theorem residualLength (B A : List Value) (j : Nat) :
    (residual B (j+1) A).length=max (A.length-(j+1)) (B.length-1) := by
  induction j generalizing A with
  | zero => exact stepLength B A
  | succ j ih =>
    change (residual B (j+1) (step B A)).length = _
    rw [ih,stepLength]
    omega

theorem supportBound (B A : List Value) (j : Nat) :
    (residual B j A).length-1 ≤ max (A.length-1) (B.length-1) := by
  cases j with
  | zero => exact Nat.le_max_left ..
  | succ j =>
    rw [residualLength]
    omega

private theorem atomBound (n : Nat) : Bounded (Int.ofNat n) (atom (Int.ofNat n)) := by
  constructor
  · change -(Int.ofNat n)*1 ≤ Int.ofNat n*1
    simp only [Int.mul_one]
    have P := Int.ofNat_zero_le n
    change 0≤Int.ofNat n at P
    omega
  · exact Int.le_refl _

private theorem weaken {m n : Int} {v : Value} (L : m≤n) (B : Bounded m v) :
    Bounded n v := by
  obtain ⟨A,C⟩ := B
  change (-m)*v.d≤v.v*1 at A
  change v.v*1≤m*v.d at C
  change (-n)*v.d≤v.v*1 ∧ v.v*1≤n*v.d
  have D := Int.le_of_lt v.pos
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.neg_le_neg L) D) A,
    Int.le_trans C (Int.mul_le_mul_of_nonneg_right L D)⟩

/-- Coefficients with weights n,n+1,... have total majorant at most
    cap times the original mass if their last possible weight is cap. -/
theorem weightedMass {A : List Value} {m : Int} (H : Mass A m) (n cap : Nat)
    (C : n+A.length≤cap+1) :
    ∃ w, Mass (weighted n A) w ∧ w≤Int.ofNat cap*m := by
  induction H generalizing n with
  | nil =>
    exact ⟨0,.nil,by rw [Int.mul_zero]; exact Int.le_refl _⟩
  | @cons x xs c d HC BC T ih =>
    have U : n≤cap := by simpa only [List.length_cons] using (show n≤cap from by
      simp only [List.length_cons] at C
      omega)
    have V : n+1+xs.length≤cap+1 := by simp only [List.length_cons] at C; omega
    obtain ⟨w,W,L⟩ := ih (n+1) V
    have F := bounded_mul HC (Int.ofNat_zero_le n) BC (atomBound n)
    refine ⟨c*Int.ofNat n+w,.cons (Int.mul_nonneg HC (Int.ofNat_zero_le n)) F W,?_⟩
    rw [Int.mul_add,Int.mul_comm (Int.ofNat cap) c]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr U) HC) L

theorem weightedRead {A : List Value} {m : Int} (H : Mass A m) (n cap : Nat)
    (C : n+A.length≤cap+1) {h : Value} (U : Bounded 1 h) :
    Bounded (Int.ofNat cap*m) (eval h (weighted n A)) := by
  obtain ⟨w,W,L⟩ := weightedMass H n cap C
  exact weaken L (onUnit W U)

theorem derivativeRead {A : List Value} {m : Int} (H : Mass A m) {h : Value} (U : Bounded 1 h) :
    Bounded (Int.ofNat (A.length-1)*m) (eval h (derivative A)) := by
  cases H with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | @cons x xs c d C E T =>
    change Bounded (Int.ofNat xs.length*(c+d)) (eval h (weighted 1 xs))
    have L : Int.ofNat xs.length*d≤Int.ofNat xs.length*(c+d) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_zero_le _)
    exact weaken L (weightedRead T 1 xs.length (by omega) U)

theorem residualDerivative {A B : List Value} {m n : Int}
    (B0 : Mass B n) (A0 : Mass A m) (j : Nat) {h : Value} (H : Bounded 1 h) :
    Bounded (Int.ofNat (max (A.length-1) (B.length-1))*(n^j*m))
      (eval h (derivative (residual B j A))) := by
  obtain ⟨r,R,L⟩ := growth B0 A0 j
  have Z := Int.ofNat_le.mpr (supportBound B A j)
  have C := Int.mul_le_mul Z L (nonneg R) (Int.ofNat_zero_le _)
  exact weaken C (derivativeRead R H)


open MasonGeneralRationalABC (Row)
open HigherQuotientRemainder0050 (slots)
open WindowOscillation (InWindow)

def slotDegree (p : Row) (l : Nat) : Nat :=
  ((SymbolicShift0000.expand p.num).drop l).length-1

theorem degreeSlots (p : Row) (l : Nat) (x : Value) :
    (slots p l x).length-1=slotDegree p l := by
  simp only [slots,slotDegree,coefficients,List.length_map]

/-- The degree cap depends only on the two original rows and offsets,
    with the same mass caps valid over the entire input window. -/
theorem stocked (p q : Row) (l k : Nat) (a b : Value) :
    ∃ M N : Int, 0≤M ∧ 0≤N ∧ ∀ x, InWindow x a b → ∀ j : Nat, ∀ h, Bounded 1 h →
      Bounded (Int.ofNat (max (slotDegree p l) (slotDegree q k))*(N^j*M))
        (eval h (derivative (residual (slots q k x) j (slots p l x)))) := by
  obtain ⟨M,P,A⟩ := RationalResidualGrowth0110.uniform (ControlledQuotientJets0050.slotControl (a:=a) (b:=b) p l)
  obtain ⟨N,Q,B⟩ := RationalResidualGrowth0110.uniform (ControlledQuotientJets0050.slotControl (a:=a) (b:=b) q k)
  exact ⟨M,N,P,Q,fun x I j _ H => by
    simpa only [degreeSlots] using residualDerivative (B x x I I) (A x x I I) j H⟩

#print axioms stepLength
#print axioms residualLength
#print axioms weightedMass
#print axioms derivativeRead
#print axioms residualDerivative
#print axioms stocked
end CoefficientPole.ResidualDerivativeMass0200
