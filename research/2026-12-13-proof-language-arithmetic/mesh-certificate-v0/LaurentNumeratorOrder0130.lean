import RationalJetRemainder0055
set_option autoImplicit false
namespace CoefficientPole.LaurentNumeratorOrder0130
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalProgram (inv)
open RationalShiftFactor0000 (power)
open HigherQuotientRemainder0050 (head step residual coefficient)
open PolynomialIntegralScalar (coefficients)
open PolynomialIntegralLinearity (merge)
local notation "M" => RealLinear.mul

def slot (A : List Value) (i : Nat) : Value := head (A.drop i)

private theorem zero {x y : Value} (S : Same x y) (Z : y.v=0) : x.v=0 := by
  change x.v*y.d=y.v*x.d at S
  rw [Z,Int.zero_mul] at S
  exact (Int.mul_eq_zero.mp S).resolve_right (Int.ne_of_gt y.pos)

private theorem addZero {x y : Value} (Z : y.v=0) : Same (add x y) x := by
  simp [Same,add,AdjacentSplice.plus,Z,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem zadd (x : Value) : Same (add (atom 0) x) x := by
  simp [Same,add,AdjacentSplice.plus,atom,Int.mul_comm]

private theorem mulOne (x : Value) : Same (M x (atom 1)) x := by
  simp [Same,RealLinear.mul,atom]

private theorem mulZero {x : Value} (Z : x.v=0) (y : Value) :
    Same (M x y) (atom 0) := by simp [Same,RealLinear.mul,atom,Z]

@[simp] private theorem slotNil (i : Nat) : slot [] i=atom 0 := by simp [slot,head]

private theorem slotMerge (A B : List Value) (i : Nat) :
    Same (slot (merge A B) i) (add (slot A i) (slot B i)) := by
  induction i generalizing A B with
  | zero =>
    cases A with
    | nil => simpa only [merge,slotNil] using (zadd (slot B _)).symm
    | cons x xs =>
      cases B with
      | nil => exact (addZero (y:=atom 0) rfl).symm
      | cons y ys => rfl
  | succ i I =>
    cases A with
    | nil => simpa only [merge,slotNil] using (zadd (slot B _)).symm
    | cons x xs =>
      cases B with
      | nil => exact (addZero (y:=atom 0) rfl).symm
      | cons y ys => exact I xs ys

private theorem slotScale (a : Value) (A : List Value) (i : Nat) :
    Same (slot (coefficients a A) i) (M (slot A i) a) := by
  induction i generalizing A with
  | zero =>
    cases A with
    | nil => exact (mulZero (x:=atom 0) rfl _).symm
    | cons x xs => rfl
  | succ i I =>
    cases A with
    | nil => exact (mulZero (x:=atom 0) rfl _).symm
    | cons x xs => exact I xs

private theorem stepSlot (A B : List Value) (i : Nat) (Z : (head A).v=0) :
    Same (slot (step B A) i) (M (slot A (i+1)) (head B)) := by
  have F : slot A.tail i=slot A (i+1) := by cases A <;> simp [slot]
  have P : (M (slot B.tail i) (neg (head A))).v=0 := by
    simp [RealLinear.mul,neg,Z]
  exact same_trans (slotMerge ..) (same_trans (carryAdd (slotScale ..) (slotScale ..))
    (same_trans (addZero P) (by rw [F]; rfl)))

theorem numerator (B A : List Value) (j : Nat) (Z : ∀ i, i<j → (slot A i).v=0) :
    Same (head (residual B j A)) (M (slot A j) (power (head B) j)) := by
  induction j generalizing A with
  | zero => exact (mulOne _).symm
  | succ j I =>
    have C := Z 0 (Nat.zero_lt_succ _)
    have D (i : Nat) (HI : i<j) : (slot (step B A) i).v=0 := by
      apply zero (stepSlot A B i C)
      change (slot A (i+1)).v*(head B).v=0
      rw [Z (i+1) (Nat.succ_lt_succ HI), Int.zero_mul]
    refine same_trans (I (step B A) D) (same_trans (prod (stepSlot A B j C) rfl) ?_)
    simp only [power,Same,RealLinear.mul,Int.mul_assoc]

theorem firstCoeff (B A : List Value) (j : Nat)
    (Z : ∀ i, i<j → (slot A i).v=0) (D : (head B).v≠0) :
    Same (coefficient B A j) (M (slot A j) (inv (head B))) := by
  unfold coefficient
  refine RationalCancellationRead2330.quotientSame _ _ _ _
    (RationalJetRemainder0055.powerNonzero _ D _) D (same_trans (prod (numerator B A j Z) rfl) ?_)
  simp only [power,Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem vanishing (B A : List Value) (j : Nat) (Z : ∀ i, i<j → (slot A i).v=0) :
    ∀ i, i<j → (coefficient B A i).v=0 := by
  intro i HI
  have T := numerator B A i (fun s S => Z s (Nat.lt_trans S HI))
  have R := zero T (show (slot A i).v*(power (head B) i).v=0 by rw [Z i HI,Int.zero_mul])
  change (head (residual B i A)).v*(inv (power (head B) (i+1))).v=0
  rw [R,Int.zero_mul]

#print axioms numerator
#print axioms firstCoeff
#print axioms vanishing
private theorem invNZ {u : Value} (D : u.v≠0) : (inv u).v≠0 := by
  by_cases P : 0<u.v
  · rw [inv,dif_pos P]
    exact Int.ne_of_gt u.pos
  · have N : 0< -u.v := by omega
    rw [inv,dif_neg P,dif_pos N]
    have T := u.pos
    intro E
    change -u.d=0 at E
    omega

theorem atOrderZeroIff (B A : List Value) (j : Nat)
    (Z : ∀ i, i<j → (slot A i).v=0) (D : (head B).v≠0) :
    (coefficient B A j).v=0 ↔ (slot A j).v=0 := by
  have E := firstCoeff B A j Z D
  constructor
  · intro C
    have T := zero E.symm C
    exact (Int.mul_eq_zero.mp T).resolve_right (invNZ D)
  · intro C
    apply zero E
    change (slot A j).v*(inv (head B)).v=0
    rw [C,Int.zero_mul]

theorem exactOrderIff (B A : List Value) (j : Nat) (D : (head B).v≠0) :
    ((∀ i, i<j → (coefficient B A i).v=0) ∧ (coefficient B A j).v≠0) ↔
    ((∀ i, i<j → (slot A i).v=0) ∧ (slot A j).v≠0) := by
  constructor
  · intro ⟨Z,C⟩
    have S0 (n : Nat) (N : n≤j) : ∀ i, i<n → (slot A i).v=0 := by
      induction n with
      | zero => intro i HI; omega
      | succ n I =>
        intro i HI
        have T := I (by omega : n≤j)
        by_cases L : i<n
        · exact T i L
        · have E : i=n := by omega
          rw [E]
          exact (atOrderZeroIff B A n T D).mp (Z n (by omega))
    have S := S0 j (Nat.le_refl _) 
    exact ⟨S, fun R => C ((atOrderZeroIff B A j S D).mpr R)⟩
  · intro ⟨Z,C⟩
    exact ⟨vanishing B A j Z, fun R => C ((atOrderZeroIff B A j Z D).mp R)⟩

#print axioms exactOrderIff
end CoefficientPole.LaurentNumeratorOrder0130
