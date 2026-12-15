import QuadraticSlope2225
set_option autoImplicit false
namespace CoefficientPole.QuadraticMiddle2230
open ModulusZone (Value)
open BernsteinWindow (gap controls stock low high quad)
open BernsteinRawQuadratic (row)
open MasonGuardRational (read)
open PoleFixture (In)

theorem positive (a b : Value) {c l q z m k : Int} (d : Nat)
    (D : 0<z) (W : 0<gap a b) (K : 0≤k)
    (C : (2*stock a b*stock a b)*z≤k*m)
    (T : BernsteinRecursive2010.run m (controls c l q (stock a b) (low a b) (high a b)) d=true)
    (x : Value) (X : In a b x) :
    (read (row c l q z D) x).d≤k*(read (row c l q z D) x).v := by
  let S := 2*stock a b*stock a b
  let A := x.d*x.d
  let Q := quad c l q x.d x.v
  have SP : 0<S := Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos a.pos b.pos))
    (Int.mul_pos a.pos b.pos)
  have AP : 0<A := Int.mul_pos x.pos x.pos
  have P : m*A≤S*Q := by
    simpa only [A,S,Q,Int.mul_assoc] using BernsteinWindow.pointBound d W X T
  have U := Int.mul_le_mul_of_nonneg_right C (Int.le_of_lt AP)
  have V := Int.mul_le_mul_of_nonneg_left P K
  have F0 : (S*z)*A≤k*(S*Q) := Int.le_trans U (by simpa only [Int.mul_assoc] using V)
  have F : z*A≤k*Q := by
    apply Int.le_of_mul_le_mul_right _ SP
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using F0
  obtain ⟨P₁,P₂⟩ := QuadraticSlope2225.read_fields c l q z D x.d x.v x.pos
  have E : QuadraticSlope2225.location x.d x.pos x.v = x := by cases x; rfl
  rw [E] at P₁ P₂
  rw [P₁,P₂]
  have M := Int.mul_le_mul_of_nonneg_right F
    (Int.mul_nonneg (Int.le_of_lt D) (Int.le_of_lt x.pos))
  simpa only [A,Q,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using M

/-- Sign-preserving variant of the window margin theorem: verifying the
    controls of the reflected row gives a genuine negative margin. -/
theorem negative (a b : Value) {c l q z m k : Int} (d : Nat)
    (D : 0<z) (W : 0<gap a b) (K : 0≤k)
    (C : (2*stock a b*stock a b)*z≤k*m)
    (T : BernsteinRecursive2010.run m (controls (-c) (-l) (-q) (stock a b) (low a b) (high a b)) d=true)
    (x : Value) (X : In a b x) :
    (read (row c l q z D) x).d≤k*(-(read (row c l q z D) x).v) := by
  have A := positive a b d D W K C T x X
  change (read (RowSignReflection.reflected (row c l q z D)) x).d ≤
    k*(read (RowSignReflection.reflected (row c l q z D)) x).v at A
  rw [(RowSignReflection.parts _ _).1,(RowSignReflection.parts _ _).2] at A
  exact A

def left : Value := ⟨1,4,by decide⟩
def right : Value := ⟨3,4,by decide⟩
def fixture : MasonGeneralRationalABC.Row := row 1 (-8) 8 1 (by decide)

theorem middle_bound (x : Value) (X : In left right x) :
    (read fixture x).d≤2*(-(read fixture x).v) :=
  negative left right (m:=256) (k:=2) 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) x X

theorem middle_strict (x : Value) (X : In left right x) : (read fixture x).v<0 :=
  have Z := (read fixture x).pos
  have B := middle_bound x X
  by omega

theorem middle_named : BernsteinLocalMargin2140.NamedAway fixture left right 2 :=
  (BernsteinLocalMargin2140.named_away_iff fixture left right 2).mpr
    (fun x X => Or.inr (middle_bound x X))

theorem endpoints_sharp :
    (read fixture left).d=2*(-(read fixture left).v) ∧
    (read fixture right).d=2*(-(read fixture right).v) := by decide

theorem no_unit_margin : ¬ BernsteinLocalMargin2140.NamedAway fixture left right 1 := by
  intro H
  have I : In left right left := ⟨by decide,by decide⟩
  have M := (BernsteinLocalMargin2140.named_away_iff fixture left right 1).mp H left I
  exact (show ¬ RationalProgram.Away 1 (read fixture left) by unfold RationalProgram.Away; decide) M

#print axioms endpoints_sharp
#print axioms no_unit_margin
#print axioms positive
#print axioms negative
#print axioms middle_bound
#print axioms middle_strict
#print axioms middle_named
end CoefficientPole.QuadraticMiddle2230
