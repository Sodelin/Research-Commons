import RateContinuity
import FiniteQuotientModulus
import PolynomialAffineCompiler
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace CoefficientPole.QuadraticChange0305
open ModulusZone (Value)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (area le)
open CutAudit (lt)
open MovingWindow (Near atom)
open PolynomialAffineCompiler (affine)
open FiniteIntervalBounds (Bounded)
open WindowOscillation (InWindow)
open SignedOrderCore (positive mulPos)
local notation "M" => RealLinear.mul

def change (r s c x : Value) : Value := add (affine r s x) (M (M x x) c)
def secant (s c x y : Value) : Value := add s (M (add x y) c)
def jacobian (s c t : Value) : Value := secant s c t t

theorem exact (r s c x y : Value) :
    Same (area x y (secant s c x y)) (add (change r s c y) (neg (change r s c x))) := by
  simp only [Same,area,AdjacentSplice.delta,secant,change,affine,add,AdjacentSplice.plus,neg,
    RealLinear.mul,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_neg,Int.neg_mul,
    Int.neg_add]
  simp only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  omega

private theorem translate {u v s : Value} {j : Int} (H : Near j u v) :
    Near j (add s u) (add s v) := by
  rw [Spike.Stack.symV s u,Spike.Stack.symV s v]
  exact ⟨fun E => H.1 ((FamilyFTC.shiftSep _ _ _ _).mp E),
    fun E => H.2 ((FamilyFTC.shiftSep _ _ _ _).mp E)⟩

/-- Exact coefficient-sensitive radius: the tag may lie off the cell,
    and the quadratic need not be monotone for this approximation. -/
theorem nearJacobian {s c x y t : Value} {B j : Int} (C : Bounded B c) (J : 0<j)
    (X : Near ((2*j)*B) x t) (Y : Near ((2*j)*B) y t) :
    Near j (secant s c x y) (jacobian s c t) :=
  translate (RateContinuity.pull J (RealLinear.slope _ _ c) C
    (by
      exact ⟨CircleCompletion.joinNear (by simpa only [←Int.mul_assoc] using X.1)
          (by simpa only [←Int.mul_assoc] using Y.1),
        CircleCompletion.joinNear (by simpa only [←Int.mul_assoc] using X.2)
          (by simpa only [←Int.mul_assoc] using Y.2)⟩))

theorem secantBound {s c x y : Value} {S B A : Int}
    (S0 : Bounded S s) (C : Bounded B c) (X : Bounded A x) (Y : Bounded A y)
    (A0 : 0≤A) (B0 : 0≤B) :
    Bounded (S+(A+A)*B) (secant s c x y) :=
  FiniteIntervalBounds.bounded_add S0
    (FiniteIntervalBounds.bounded_mul (Int.add_nonneg A0 A0) B0
      (FiniteIntervalBounds.bounded_add X Y) C)

theorem lip (r : Value) {s c x y : Value} {S B A j : Int}
    (S0 : Bounded S s) (C : Bounded B c) (X : Bounded A x) (Y : Bounded A y)
    (A0 : 0≤A) (B0 : 0≤B) (J : 0<j)
    (N : Near (j*(S+(A+A)*B)) x y) :
    Near j (change r s c x) (change r s c y) :=
  RateContinuity.pull J (exact r s c x y) (secantBound S0 C X Y A0 B0) N

theorem windowLip (r s c a b : Value) :
    ∃ L : Int, 0<L ∧ ∀ j : Int, 0<j → ∀ x y, InWindow x a b → InWindow y a b →
      Near (j*L) x y → Near j (change r s c x) (change r s c y) := by
  obtain ⟨A,AP,AB⟩ := CubicTiltFTC.major a b
  have S := FiniteScalarModulus.major_bounds s
  have B := FiniteScalarModulus.major_bounds c
  have A0 := Int.le_of_lt AP
  have B0 := Int.le_of_lt B.1
  have LP := Int.add_pos_of_pos_of_nonneg S.1 (Int.mul_nonneg (Int.add_nonneg A0 A0) B0)
  exact ⟨_,LP,fun _ J x y WX WY N => lip r S.2 B.2 (AB x WX) (AB y WY) A0 B0 J N⟩

private theorem grow {f g x y z : Value} (E : Same (area x y z) (add g (neg f)))
    (X : lt x y) (Z : 0<z.v) : lt f g := by
  have A : 0<AdjacentSplice.delta y x := (SignedOrderCore.gap _ _).mp X
  have P : 0<(area x y z).v := Int.mul_pos A Z
  change (area x y z).v*(g.d*f.d)=(g.v*f.d+(-f.v)*g.d)*(area x y z).d at E
  rw [Int.neg_mul,←Int.sub_eq_add_neg] at E
  have T : 0<(g.v*f.d-f.v*g.d)*(area x y z).d :=
    E ▸ Int.mul_pos P (Int.mul_pos g.pos f.pos)
  apply (SignedOrderCore.gap _ _).mpr
  exact Int.lt_of_not_ge (fun H => (Int.not_le_of_gt T)
    (Int.mul_nonpos_of_nonpos_of_nonneg H (Int.le_of_lt (area x y z).pos)))

theorem strictly (r s c : Value) {x y : Value} (X : lt x y)
    (Z : 0<(secant s c x y).v) : lt (change r s c x) (change r s c y) :=
  grow (exact r s c x y) X Z

theorem strictlyReverse (r s c : Value) {x y : Value} (X : lt x y)
    (Z : (secant s c y x).v<0) : lt (change r s c y) (change r s c x) := by
  have E := exact r s c y x
  have A : AdjacentSplice.delta x y<0 := by
    change x.v*y.d-y.v*x.d<0
    exact Int.sub_neg_of_lt X
  have P : 0<(area y x (secant s c y x)).v := Int.mul_pos_of_neg_of_neg A Z
  let f := change r s c y
  let g := change r s c x
  change (area y x (secant s c y x)).v*(g.d*f.d)=(g.v*f.d+(-f.v)*g.d)*(area y x (secant s c y x)).d at E
  rw [Int.neg_mul,←Int.sub_eq_add_neg] at E
  have T : 0<(g.v*f.d-f.v*g.d)*(area y x (secant s c y x)).d :=
    E ▸ Int.mul_pos P (Int.mul_pos g.pos f.pos)
  apply (SignedOrderCore.gap _ _).mpr
  exact Int.lt_of_not_ge (fun H => (Int.not_le_of_gt T)
    (Int.mul_nonpos_of_nonpos_of_nonneg H (Int.le_of_lt (area y x (secant s c y x)).pos)))

#print axioms exact
#print axioms nearJacobian
#print axioms lip
#print axioms windowLip
#print axioms strictly
#print axioms strictlyReverse
end CoefficientPole.QuadraticChange0305
