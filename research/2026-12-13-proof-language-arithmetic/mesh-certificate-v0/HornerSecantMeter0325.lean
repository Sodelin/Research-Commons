import HornerNonlinearPush0325
set_option autoImplicit false
namespace CoefficientPole.HornerSecantMeter0325
open ModulusZone (Value)
open MovingWindow (Near atom)
open FiniteIntervalBounds (Bounded bounded_mul bounded_add)
open FiniteHornerModulus (eval enclosure enclosure_pos encloses)
open FiniteHornerSecant (secant)
open FiniteModulusSum (monotone)

def major (b : Int) : List Value → Int
  | [] => 1
  | _::A => enclosure b A + b * major b A

theorem majorPositive {b : Int} (B : 0<b) (A : List Value) : 0<major b A := by
  induction A with
  | nil => exact (by decide : (0:Int)<1)
  | cons _ A IH => exact Int.add_pos (enclosure_pos B A) (Int.mul_pos B IH)

theorem bound {b : Int} (B : 0<b) (A : List Value) {x y : Value}
    (X : Bounded b x) (Y : Bounded b y) : Bounded (major b A) (secant x y A) := by
  induction A with
  | nil => exact (FiniteScalarModulus.major_bounds (atom 0)).2
  | cons _ A IH =>
    exact bounded_add (encloses B X A)
      (bounded_mul (Int.le_of_lt B) (Int.le_of_lt (majorPositive B A)) Y IH)

def meter (b : Int) : List Value → Int → Int
  | [],_ => 1
  | _::A,j => max (FiniteHornerModulus.meter b A (2*j))
      (max (((2*(2*j))*major b A)) (meter b A ((2*(2*j))*b)))

theorem continuity {b : Int} (B : 0<b) (A : List Value) {j : Int} (J : 0<j) :
    0<meter b A j ∧ ∀ x y u v, Bounded b x → Bounded b y → Bounded b u → Bounded b v →
      Near (meter b A j) x u → Near (meter b A j) y v →
      Near j (secant x y A) (secant u v A) := by
  induction A generalizing j with
  | nil =>
    refine ⟨(by decide : (0:Int)<1), fun _ _ _ _ _ _ _ _ _ _ => ?_⟩
    exact CanonicalSecant.same_near J rfl
  | cons _ A IH =>
    have two : (0:Int)<2 := by decide
    have j2 := Int.mul_pos two J
    have j4 := Int.mul_pos two j2
    obtain ⟨ep,ER⟩ := FiniteHornerModulus.continuity B A j2
    obtain ⟨sp,SR⟩ := IH (Int.mul_pos j4 B)
    have mp := Int.mul_pos j4 (majorPositive B A)
    let f := FiniteHornerModulus.meter b A (2*j)
    let g := (2*(2*j))*major b A
    let h := meter b A ((2*(2*j))*b)
    change 0<max f (max g h) ∧ _
    have F := Int.le_max_left f (max g h)
    have G := Int.le_trans (Int.le_max_left g h) (Int.le_max_right f (max g h))
    have H := Int.le_trans (Int.le_max_right g h) (Int.le_max_right f (max g h))
    refine ⟨Int.lt_of_lt_of_le ep F, fun x y u v X Y U V NX NY => ?_⟩
    have L := ER x u X U (monotone ep F NX)
    have R := FiniteProductModulus.bounded_product_near j2 V (bound B A X Y)
      (monotone mp G NY) (SR x y u v X Y U V (monotone sp H NX) (monotone sp H NY))
    exact ⟨CircleCompletion.joinNear L.1 R.1,CircleCompletion.joinNear L.2 R.2⟩

/-- Explicit rational precision for comparing a secant with a derivative
    at a possibly off-cell tag. No existence oracle for the cutoff. -/
theorem diagonalAt {b : Int} (B : 0<b) (A : List Value) {j : Int} (J : 0<j)
    {x y t : Value} (X : Bounded b x) (Y : Bounded b y) (T : Bounded b t)
    (NX : Near (meter b A j) x t) (NY : Near (meter b A j) y t) :
    Near j (secant x y A) (HornerNonlinearPush0325.jacobian A t) := by
  have E := (continuity B A J).2 x y t t X Y T T NX NY
  have D := FiniteHornerDerivative.diagonal t A
  exact ⟨fun bad => E.1 (GaugeReplay.carrySep rfl D.symm bad),
    fun bad => E.2 (GaugeReplay.carrySep D.symm rfl bad)⟩

#print axioms diagonalAt
#print axioms majorPositive
#print axioms bound
#print axioms continuity
end CoefficientPole.HornerSecantMeter0325
