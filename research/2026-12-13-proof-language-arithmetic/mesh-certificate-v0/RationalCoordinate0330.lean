import HornerQuotientSecant0200
import CompletedQuotientLocal0250
import PolynomialSecantRate0325
set_option autoImplicit false
namespace CoefficientPole.RationalCoordinate0330
open ModulusZone (Value)
open WindowOscillation (InWindow)
open FiniteQuotientModulus (Control horner horner_secant guarded_inverse)
open FiniteHornerModulus (eval)
open AdjacentSplice (Same same_trans)
open RationalProgram (Away inv)
open WindowSlope (le area)
open MovingWindow (Near)
open SignedOrderCore (positive mulPos)
open HornerQuotientSecant0200 (value deriv)
local notation "M" => RealLinear.mul

def Guard (B : List Value) (a b : Value) : Prop :=
  ∃ n : Int, 0<n ∧ ∀ x, InWindow x a b → Away n (eval x B)

abbrev jacobian := deriv

/-- Read the denominator-safe algebraic secant on the chart. Outside it,
    where the rational evaluator is already totalized, use its canonical
    secant only as a definition, not as any extra continuity assumption. -/
def slope (A B : List Value) (x y : Value) : Value :=
  if (eval x B).v≠0 ∧ (eval y B).v≠0 then HornerQuotientSecant0200.slope A B x y
  else CanonicalSecant.reading (value A B) (jacobian A B) x y

theorem valueSame (A B : List Value) {x y : Value} (E : Same x y) :
    Same (value A B x) (value A B y) :=
  QuotientPacket.val_same A B E

theorem exact (A B : List Value) :
    NonlinearTaggedPush0305.Exact (value A B) (slope A B) := by
  intro x y
  unfold slope
  split
  · rename_i H
    exact HornerQuotientSecant0200.exact A B x y H.1 H.2
  · exact CanonicalSecant.exact (valueSame A B)

theorem onChart (A B : List Value) {a b x y : Value} (G : Guard B a b)
    (X : InWindow x a b) (Y : InWindow y a b) : slope A B x y = HornerQuotientSecant0200.slope A B x y := by
  obtain ⟨n,N,H⟩ := G
  exact if_pos ⟨TernarySecantGuard0215.nonzero (H x X),TernarySecantGuard0215.nonzero (H y Y)⟩

theorem diagonal (A B : List Value) (x : Value) :
    Same (slope A B x x) (jacobian A B x) := by
  unfold slope
  split
  · exact HornerQuotientSecant0200.diagonal A B x
  · rw [CanonicalSecant.diagonal (F:=value A B) (D:=jacobian A B) (show Same x x from rfl)]
    rfl

theorem rawControl (A B : List Value) {a b : Value} (G : Guard B a b) :
    Control (HornerQuotientSecant0200.slope A B) a b := by
  obtain ⟨n,N,H⟩ := G
  have U := horner B (a:=a) (b:=b)
  have K := CompletedQuotientLocal0250.reciprocal (U.product U.flip) (mulPos N N)
    (fun x y X Y => SquarefreeGuardTransfer.away_product N N (H x X) (H y Y))
  exact (((horner_secant A).product U).sum (((horner A).product (horner_secant B)).reflect)).product K

theorem control (A B : List Value) {a b : Value} (G : Guard B a b) : Control (slope A B) a b := by
  have C := rawControl A B G
  obtain ⟨K,KP,KB⟩ := C.bound
  refine ⟨⟨K,KP,fun x y X Y => ?_⟩,?_⟩
  · rw [onChart A B G X Y]
    exact KB x y X Y
  · intro j J
    obtain ⟨i,I,T⟩ := C.near j J
    refine ⟨i,I,fun x y u v X Y U V XU YV => ?_⟩
    rw [onChart A B G X Y,onChart A B G U V]
    exact T x y u v X Y U V XU YV

theorem valueControl (A B : List Value) {a b : Value} (G : Guard B a b) :
    NamedQuotient.Controlled (value A B) a b := by
  obtain ⟨n,N,H⟩ := G
  exact (horner A).product (guarded_inverse B N H)

theorem jacobianNear (A B : List Value) {a b : Value} (G : Guard B a b)
    {j : Int} (J : 0<j) :
    ∃ i : Int, 0<i ∧ ∀ x y t, InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → Near j (slope A B x y) (jacobian A B t) := by
  obtain ⟨i,I,T⟩ := (control A B G).near j J
  refine ⟨i,I,fun x y t X Y W U V => ?_⟩
  have N := T x y t t X Y W W U V
  have D := diagonal A B t
  exact ⟨fun E => N.1 (GaugeReplay.carrySep rfl D.symm E),
    fun E => N.2 (GaugeReplay.carrySep D.symm rfl E)⟩

theorem jacobianControl (A B : List Value) {a b : Value} (G : Guard B a b) :
    NamedQuotient.Controlled (jacobian A B) a b := by
  have C := control A B G
  obtain ⟨K,KP,KB⟩ := C.bound
  refine ⟨⟨K,KP,fun x _ X _ => ?_⟩,?_⟩
  · have T := KB x x X X
    have D := diagonal A B x
    exact ⟨GaugeReplay.carryLe rfl D T.1,GaugeReplay.carryLe D rfl T.2⟩
  · intro j J
    obtain ⟨i,I,T⟩ := C.near j J
    refine ⟨i,I,fun x _ y _ X _ Y _ U _ => ?_⟩
    have D := diagonal A B x
    have E := diagonal A B y
    have V := T x x y y X X Y Y U U
    exact ⟨fun K => V.1 (GaugeReplay.carrySep D.symm E.symm K),
      fun K => V.2 (GaugeReplay.carrySep E.symm D.symm K)⟩

#print axioms exact
#print axioms diagonal
#print axioms control
#print axioms valueControl
#print axioms jacobianNear
#print axioms jacobianControl
end CoefficientPole.RationalCoordinate0330
