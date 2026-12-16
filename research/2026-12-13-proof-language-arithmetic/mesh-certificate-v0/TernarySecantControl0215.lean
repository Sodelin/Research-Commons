import NamedTernaryPolynomial0215
import OffCenterQuotientSecant0200
set_option autoImplicit false
namespace CoefficientPole.TernarySecantControl0215
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MovingWindow (atom)
open NamedTernaryPolynomial0215 (Control)
open ControlledQuotientJets0050 (ListControl slotControl leading)
open CompletedTaylorCleared0055 (dispControl)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (slots)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open RationalProgram (inv)
local notation "M" => RealLinear.mul
variable {a b : Value} {A : Value → Value → List Value} {F U V : Value → Value → Value}

theorem lift12 (C : FiniteQuotientModulus.Control F a b) :
    Control (fun x y _ => F x y) a b := by
  obtain ⟨N,P,E⟩ := C.bound
  refine ⟨⟨N,P,fun x y _ HX HY _ => E x y HX HY⟩,?_⟩
  intro j J
  obtain ⟨m,Pm,E⟩ := C.near j J
  exact ⟨m,Pm,fun x y _ u v _ HX HY _ HU HV _ X Y _ => E x y u v HX HY HU HV X Y⟩

theorem lift13 (C : FiniteQuotientModulus.Control F a b) :
    Control (fun x _ z => F x z) a b := by
  obtain ⟨N,P,E⟩ := C.bound
  refine ⟨⟨N,P,fun x _ z HX _ HZ => E x z HX HZ⟩,?_⟩
  intro j J
  obtain ⟨m,Pm,E⟩ := C.near j J
  exact ⟨m,Pm,fun x _ z u _ w HX _ HZ HU _ HW X _ Z => E x z u w HX HZ HU HW X Z⟩

private theorem zero : Control (fun _ _ _ => atom 0) a b :=
  lift12 (ControlledQuotientJets0050.leading (ListControl.nil (a:=a) (b:=b)))

/-- A varying coefficient list and displacement are jointly controlled
    by recursion, not by fixing the expansion point. -/
theorem evalControl (C : ListControl a b A) {P : Value → Value → Value → Value}
    (U : Control P a b) :
    Control (fun x y z => eval (P x y z) (A x y)) a b := by
  induction C with
  | nil => exact zero
  | cons f _ I => exact (U.product I).sum (lift12 f)

/-- For off-center secants the moving coefficient register is shared;
    the two moving evaluation points are not presumed equal. -/
theorem secantControl (C : ListControl a b A) {P Q : Value → Value → Value → Value}
    (U : Control P a b) (V : Control Q a b) :
    Control (fun x y z => secant (P x y z) (Q x y z) (A x y)) a b := by
  induction C with
  | nil => exact zero
  | cons _ C I => exact (evalControl C U).sum (V.product I)

def numerator (p q : Row) (l k : Nat) (x y z : Value) : Value :=
  let h := disp x y
  let w := disp x z
  let A := slots p l x
  let B := slots q k x
  add (M (secant h w A) (eval h B)) (neg (M (eval h A) (secant h w B)))

def denominator (q : Row) (k : Nat) (x y z : Value) : Value :=
  M (eval (disp x y) (slots q k x)) (eval (disp x z) (slots q k x))

theorem numeratorControl (p q : Row) (l k : Nat) : Control (numerator p q l k) a b := by
  have L : Control (fun x y _ => disp x y) a b := lift12 dispControl
  have R : Control (fun x _ z => disp x z) a b := lift13 dispControl
  exact ((secantControl (slotControl p l) L R).product (evalControl (slotControl q k) L)).sum
    (((evalControl (slotControl p l) L).product (secantControl (slotControl q k) L R)).reflect)

theorem denominatorControl (q : Row) (k : Nat) : Control (denominator q k) a b :=
  (evalControl (slotControl q k) (lift12 dispControl)).product
    (evalControl (slotControl q k) (lift13 dispControl))

theorem recode (p q : Row) (l k : Nat) (x y z : Value) :
    OffCenterQuotientSecant0200.read p q l k x y z =
      M (numerator p q l k x y z) (inv (denominator q k x y z)) := rfl

#print axioms evalControl
#print axioms secantControl
#print axioms numeratorControl
#print axioms denominatorControl
#print axioms recode
theorem lift23 (C : FiniteQuotientModulus.Control F a b) :
    Control (fun _ y z => F y z) a b := by
  obtain ⟨N,P,E⟩ := C.bound
  refine ⟨⟨N,P,fun _ y z _ HY HZ => E y z HY HZ⟩,?_⟩
  intro j J
  obtain ⟨m,Pm,E⟩ := C.near j J
  exact ⟨m,Pm,fun _ y z _ v w _ HY HZ _ HV HW _ Y Z => E y z v w HY HZ HV HW Y Z⟩

theorem areaEq (x y z : Value) : WindowSlope.area x y z = M (disp x y) z := by
  have ext {a b : Value} (N : a.v=b.v) (D : a.d=b.d) : a=b := by
    cases a; cases b; cases N; cases D; rfl
  apply ext
  · simp only [WindowSlope.area,RealLinear.mul,disp,add,AdjacentSplice.plus,AdjacentSplice.delta,neg,Int.neg_mul,Int.sub_eq_add_neg]
  · rfl

theorem areaControl {P : Value → Value → Value → Value} (C : Control P a b) :
    Control (fun x y z => WindowSlope.area y z (P x y z)) a b := by
  simp only [areaEq]
  exact (lift23 dispControl).product C

#print axioms areaControl
end CoefficientPole.TernarySecantControl0215
