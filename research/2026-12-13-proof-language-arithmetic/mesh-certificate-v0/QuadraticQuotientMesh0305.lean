import QuadraticChangeWindow0305
import UniformNonlinearPush0305
import NonlinearJointCompletion0305
import CompletedQuotientLocal0250
import ControlledMapOrder0305
set_option autoImplicit false
namespace CoefficientPole.QuadraticQuotientMesh0305
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (area le)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore (positive mulPos oneRep)
open QuadraticChange0305 (change secant jacobian)
open ValueJetMeshComparison0245 (actualGraph actualValue)
open DerivativeSeriesChart0155 (Chart)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedContinuity (Center)
open NamedGraph (Agree)
open GaugeReplay (carryLe)
local notation "M" => RealLinear.mul

def PositiveGuard (s c a b : Value) : Prop :=
  (0≤c.v ∧ 0<(jacobian s c a).v) ∨ (c.v≤0 ∧ 0<(jacobian s c b).v)

theorem control (r s c a b : Value) : NamedQuotient.Controlled (change r s c) a b := by
  obtain ⟨A,AP,AB⟩ := CubicTiltFTC.major a b
  obtain ⟨L,LP,F⟩ := QuadraticChange0305.windowLip r s c a b
  have RP := (FiniteScalarModulus.major_bounds r).1
  have SP := (FiniteScalarModulus.major_bounds s).1
  have CP := (FiniteScalarModulus.major_bounds c).1
  have A0 := Int.le_of_lt AP
  have P := Int.add_pos (Int.add_pos RP (Int.mul_pos AP SP)) (Int.mul_pos (Int.mul_pos AP AP) CP)
  exact ⟨⟨_,P,fun x _ X _ =>
    bounded_add (bounded_add (FiniteScalarModulus.major_bounds r).2
      (bounded_mul A0 (Int.le_of_lt SP) (AB x X) (FiniteScalarModulus.major_bounds s).2))
      (bounded_mul (Int.mul_nonneg A0 A0) (Int.le_of_lt CP)
        (bounded_mul A0 A0 (AB x X) (AB x X)) (FiniteScalarModulus.major_bounds c).2)⟩,
    fun j J => ⟨j*L,mulPos J LP,fun x _ y _ X _ Y _ H _ => F j J x y X Y H⟩⟩

private theorem stretch {r s c x y d : Value} {k : Int} (KP : 0<k)
    (DP : 0<d.v) (D : le d (secant s c x y)) (S : RelationalTail.Sep k x y) :
    RelationalTail.Sep (k*d.d) (change r s c x) (change r s c y) := by
  let z := secant s c x y
  let u := change r s c x
  let v := change r s c y
  have E := QuadraticChange0305.exact r s c x y
  change (area x y z).v*(v.d*u.d)=(v.v*u.d+ -u.v*v.d)*(area x y z).d at E
  rw [Int.neg_mul,←Int.sub_eq_add_neg] at E
  have A := Int.mul_le_mul_of_nonneg_right (show 1≤d.v by omega) (Int.le_of_lt z.pos)
  rw [Int.one_mul] at A
  have C : z.d ≤ z.v*d.d := Int.le_trans A D
  have P : 0<k*AdjacentSplice.delta y x := Int.lt_of_lt_of_le (Int.mul_pos x.pos y.pos) S
  have B := Int.mul_le_mul_of_nonneg_right S (Int.le_of_lt z.pos)
  have Q := Int.mul_le_mul_of_nonneg_left C (Int.le_of_lt P)
  have V : (area x y z).d ≤ (k*d.d)*(area x y z).v := by
    change y.d*x.d*z.d ≤ (k*d.d)*(AdjacentSplice.delta y x*z.v)
    have H := Int.le_trans B Q
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using H
  change u.d*v.d ≤ (k*d.d)*(v.v*u.d-u.v*v.d)
  apply Int.le_of_mul_le_mul_right _ (area x y z).pos
  have W := Int.mul_le_mul_of_nonneg_right V (Int.le_of_lt (Int.mul_pos v.pos u.pos))
  calc
    (u.d*v.d)*(area x y z).d = (area x y z).d*(v.d*u.d) := by ac_rfl
    _ ≤ ((k*d.d)*(area x y z).v)*(v.d*u.d) := W
    _ = ((k*d.d)*(v.v*u.d-u.v*v.d))*(area x y z).d := by rw [Int.mul_assoc,E,←Int.mul_assoc]

theorem rate (r s c : Value) {a b : Value} (S : PositiveGuard s c a b) :
    ControlledMapOrder0305.Rate (change r s c) a b := by
  intro k K
  rcases S with ⟨C,L⟩|⟨C,L⟩
  · exact ⟨k*(jacobian s c a).d,mulPos K (jacobian s c a).pos,
      fun x y X Y H => stretch K L ((QuadraticChangeWindow0305.secantBand X Y).1 C).1 H⟩
  · exact ⟨k*(jacobian s c b).d,mulPos K (jacobian s c b).pos,
      fun x y X Y H => stretch K L ((QuadraticChangeWindow0305.secantBand X Y).2 C).1 H⟩

def pulled (p q : Row) (l k : Nat) (r s c : Value) (x : Value) : RationalDensity.Graph :=
  NonlinearTaggedPush0305.pull (change r s c) (jacobian s c) (actualGraph p q l k (change r s c x))

theorem imageWindow (r s c : Value) {a b : Value} (O : le a b) (S : PositiveGuard s c a b) :
    ∀ x, InWindow x a b → InWindow (change r s c x) (change r s c a) (change r s c b) := by
  have T := QuadraticChangeWindow0305.monotone r s c S
  exact fun x X => ⟨T a x ⟨SignedOrderCore.refl _,O⟩ X X.1,
    T x b X ⟨O,SignedOrderCore.refl _⟩ X.2⟩

theorem push (p q : Row) (l k : Nat) (r s c : Value) {a b : Value} {X : Family} {h P N : Int}
    (O : le a b) (S : PositiveGuard s c a b)
    (C : Chart p q l k (change r s c a) (change r s c b) X h P N) :
    NonlinearJointCompletion0305.BlockPush (change r s c) a b (change r s c a) (change r s c b)
      (pulled p q l k r s c) (actualGraph p q l k) := by
  intro j J n
  obtain ⟨A,AP,AB⟩ := (CompletedQuotientLocal0250.control p q l k C).bound
  have W := imageWindow r s c O S
  have N0 : 0 < Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
  have M0 := QuadraticChangeWindow0305.monotone r s c S
  have D (x : Value) (X' : InWindow x a b) : ∀ t z, InWindow t a b →
      actualGraph p q l k (change r s c x) (change r s c t) z → Bounded A z :=
    fun t z T E => let B := AB _ _ (W x X') (W t T)
      ⟨carryLe rfl E B.1,carryLe E rfl B.2⟩
  obtain ⟨i,I,K⟩ := UniformNonlinearPush0305.quadratic r s c a b
    (fun x => actualGraph p q l k (change r s c x)) AP (fun x t z X T G => D x X t z T G) M0 N0 J
  obtain ⟨k0,K0⟩ := oneRep I
  change i=Int.ofNat k0+1 at K0
  exact ⟨k0,fun x u v w X' U V H =>
    K _ (K0.symm ▸ Int.le_refl i) x u v w X' U V H⟩

theorem completed (p q : Row) (l k : Nat) (r s c : Value) {a b : Value}
    {X U V Z : Family} {h P N : Int}
    (O : le a b) (S : PositiveGuard s c a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change r s c a) (change r s c b) Z h P N)
    (E : ∃ w, Upper U w ∧ Lower V w) :
    let f := change r s c
    let F := ParametricMesh0230.jointRead (pulled p q l k r s c) a b X U V
    let target := OrderFreeValueIntegral0255.integral p q l k (f a) (f b)
      (NamedQuotient.name a b f X) (NamedQuotient.name a b f U) (NamedQuotient.name a b f V)
    Supply F ∧ Cauchy F ∧ Agree F target := by
  let f := change r s c
  have B := imageWindow r s c O S
  have A := (B a ⟨SignedOrderCore.refl _,O⟩).2
  have H := control r s c a b
  have X' := CompletedControlledMap0305.mapCenter O H HX B
  have U' := CompletedControlledMap0305.mapCenter O H HU B
  have V' := CompletedControlledMap0305.mapCenter O H HV B
  have C' : Chart p q l k (f a) (f b) (NamedQuotient.name a b f X) h P N := ⟨X',C.2⟩
  have D := ControlledMapOrder0305.forward O H HU HV E (rate r s c S)
  have M0 : ∀ Y, Center a b Y →
      NonlinearJointCompletion0305.ApproxMap f a b Y (NamedQuotient.name a b f Y) := by
    intro Y HY n
    have N1 : 0 < Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
    obtain ⟨i,I,Q⟩ := CompletedControlledMap0305.mapSample H HY.1 N1
    obtain ⟨k,K⟩ := oneRep I
    change i=Int.ofNat k+1 at K
    exact ⟨k,fun x X' N => Q x X' (K.symm ▸ N)⟩
  exact NonlinearJointCompletion0305.quotient p q l k O A HX HU HV C' U' V' E D B
    (QuadraticChangeWindow0305.strict r s c S) (M0 X HX) (M0 U HU) (M0 V HV)
    (fun x t _ _ TL TR TT TH => ⟨t,_,TL,TR,TT,TH,actualValue p q l k (f x) (f t),rfl,rfl⟩)
    (push p q l k r s c O S C)

#print axioms control
#print axioms rate
#print axioms push
#print axioms completed
end CoefficientPole.QuadraticQuotientMesh0305
