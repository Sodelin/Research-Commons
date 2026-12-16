import QuadraticQuotientMesh0305
import QuadraticCriticalSplit0315
import AffineQuotientGraph0300
set_option autoImplicit false
namespace CoefficientPole.GuardedQuadraticQuotient0320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center)
open WindowSlope (le)
open WindowOscillation (InWindow)
open FiniteQuotientModulus (Control)
open FiniteIntervalBounds (Bounded)
open SignedOrderCore (positive mulPos)
open QuadraticChange0305 (change secant jacobian)
open QuadraticQuotientMesh0305 (pulled)
open ValueJetMeshComparison0245 (actualValue actualGraph)
open DerivativeSeriesChart0155 (Chart)
open NamedBivariatePolynomial0030 (evaluate)
open NamedLeadingBivariate0010 (suffix)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryLe)
open MovingWindow (Near)
local notation "M" => RealLinear.mul

def ordinate (p q : Row) (l k : Nat) (r s c x t : Value) : Value :=
  M (actualValue p q l k (change r s c x) (change r s c t)) (jacobian s c t)

def pinnedOrdinate (p q : Row) (l k : Nat) (r s c x t : Value) : Value :=
  M (actualValue p q l k x (change r s c t)) (jacobian s c t)

theorem jacobianControl (s c : Value) {a b : Value} :
    Control (fun _ t => jacobian s c t) a b := by
  obtain ⟨A,AP,AB⟩ := CubicTiltFTC.major a b
  let C := FiniteScalarModulus.major c
  obtain ⟨CP,CB⟩ := FiniteScalarModulus.major_bounds c
  obtain ⟨SP,SB⟩ := FiniteScalarModulus.major_bounds s
  have L := Int.add_pos_of_pos_of_nonneg SP
    (Int.mul_nonneg (Int.add_nonneg (Int.le_of_lt AP) (Int.le_of_lt AP)) (Int.le_of_lt CP))
  refine ⟨⟨_,L,fun _ t _ WT => QuadraticChange0305.secantBound SB CB (AB t WT) (AB t WT)
    (Int.le_of_lt AP) (Int.le_of_lt CP)⟩,?_⟩
  intro j J
  exact ⟨(2*j)*C,mulPos (mulPos (positive 1) J) CP,fun _ t _ v _ _ _ _ _ T =>
    QuadraticChange0305.nearJacobian (s:=s) CB J T T⟩

theorem pullControl (r s c : Value) {a b d e : Value} {F : Value → Value → Value}
    (C : Control F d e) (B : ∀ x, InWindow x a b → InWindow (change r s c x) d e) :
    Control (fun x t => F (change r s c x) (change r s c t)) a b := by
  obtain ⟨L,LP,FN⟩ := QuadraticChange0305.windowLip r s c a b
  obtain ⟨A,AP,AB⟩ := C.bound
  refine ⟨⟨A,AP,fun x t X T => AB _ _ (B x X) (B t T)⟩,?_⟩
  intro j J
  obtain ⟨i,I,N⟩ := C.near j J
  exact ⟨i*L,mulPos I LP,fun x t y v X T Y V XY TV =>
    N _ _ _ _ (B x X) (B t T) (B y Y) (B v V) (FN i I x y X Y XY) (FN i I t v T V TV)⟩

theorem control (p q : Row) (l k : Nat) (r s c : Value) {a b d e : Value}
    {Z : Family} {h P N : Int} (C : Chart p q l k d e Z h P N)
    (B : ∀ x, InWindow x a b → InWindow (change r s c x) d e) :
    Control (ordinate p q l k r s c) a b :=
  (pullControl r s c (CompletedQuotientLocal0250.control p q l k C) B).product (jacobianControl s c)

theorem pinned (p q : Row) (l k : Nat) (r s c : Value) {a b d e x : Value}
    {Z : Family} {h P N : Int} (C : Chart p q l k d e Z h P N)
    (X : InWindow x d e) (B : ∀ t, InWindow t a b → InWindow (change r s c t) d e) :
    NamedQuotient.Controlled (pinnedOrdinate p q l k r s c x) a b := by
  obtain ⟨L,LP,FN⟩ := QuadraticChange0305.windowLip r s c a b
  have H := CompletedQuotientLocal0250.control p q l k C
  obtain ⟨A,AP,AB⟩ := H.bound
  have C0 : Control (fun _ t => actualValue p q l k x (change r s c t)) a b := by
    refine ⟨⟨A,AP,fun _ t _ T => AB _ _ X (B t T)⟩,?_⟩
    intro j J
    obtain ⟨i,I,U⟩ := H.near j J
    exact ⟨i*L,mulPos I LP,fun _ t _ v _ T _ V _ TV =>
      U _ _ _ _ X (B t T) X (B v V) (CanonicalSecant.same_near I rfl) (FN i I t v T V TV)⟩
  exact (C0.product (jacobianControl s c)).flip

theorem graph (p q : Row) (l k : Nat) (r s c x t w : Value) :
    pulled p q l k r s c x t w ↔ Same (ordinate p q l k r s c x t) w := by
  constructor
  · rintro ⟨z,Z,H⟩
    exact same_trans (prod Z (show Same (jacobian s c t) (jacobian s c t) from rfl)) H.symm
  · intro H
    exact ⟨actualValue p q l k (change r s c x) (change r s c t),rfl,H.symm⟩

theorem bound (p q : Row) (l k : Nat) (r s c : Value) {a b d e : Value}
    {Z : Family} {h P N : Int} (C : Chart p q l k d e Z h P N)
    (B : ∀ x, InWindow x a b → InWindow (change r s c x) d e) :
    ∃ A : Int, 0<A ∧ ∀ x t w, InWindow x a b → InWindow t a b →
      pulled p q l k r s c x t w → Bounded A w := by
  obtain ⟨A,AP,H⟩ := (control p q l k r s c C B).bound
  refine ⟨A,AP,fun x t w X T W => ?_⟩
  have V := (graph p q l k r s c x t w).mp W
  exact ⟨carryLe rfl V (H x t X T).1,carryLe V rfl (H x t X T).2⟩

theorem completed (p q : Row) (l k : Nat) (r s c : Value) {a b d e : Value}
    {X Y Z : Family} {h P N : Int} (O : le a b) (HX : Center a b X) (HY : Center a b Y)
    (C : Chart p q l k d e Z h P N)
    (B : ∀ x, InWindow x a b → InWindow (change r s c x) d e) :
    Supply (evaluate a b (ordinate p q l k r s c) X Y) ∧
      Cauchy (evaluate a b (ordinate p q l k r s c) X Y) :=
  NamedBivariatePolynomial0030.completion (control p q l k r s c C B) O HX HY

theorem denominatorGuard (p q : Row) (l k : Nat) (r s c : Value) {a b d e : Value}
    {Z : Family} {h P N : Int} (C : Chart p q l k d e Z h P N)
    (B : ∀ x, InWindow x a b → InWindow (change r s c x) d e)
    {x t : Value} (X : InWindow x a b) (T : InWindow t a b) :
    RationalProgram.Away (2*(2*h)) (suffix q k (change r s c x) (change r s c t)) := by
  have H := mulPos (positive 1) (mulPos (positive 1) C.2.1)
  exact SquarefreeGuardTransfer.same_away H
    (HigherQuotientRemainder0050.evalSlots q k (change r s c x) (change r s c t))
    (DerivativeChartGuards0210.fromChart p q l k C _ _ (B x X) (B t T)).2

#print axioms jacobianControl
#print axioms pullControl
#print axioms pinned
#print axioms graph
#print axioms control
#print axioms bound
#print axioms completed
#print axioms denominatorGuard
end CoefficientPole.GuardedQuadraticQuotient0320
