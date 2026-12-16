import CompletedSignedQuotientForward0255
set_option autoImplicit false
namespace CoefficientPole.SignedPointDerivativeUnique0255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open OrientedJointQuotientFTC0225 (Orientation)
open OrientedValueIntegral0250 (read ready)
open SignedQuotient (rate Apart)
open CompletedOffCenterSecant0215 (value)
open SignedOrderCore (weak positive mulPos)
open MovingWindow (atom)
open WindowOscillation (InWindow)

def quotient (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) {V : Family}
    (D : Orientation Y V) : Family :=
  rate Y (constant (atom 0)) V (read p q l k a b X D)

def IsDerivative (p q : Row) (l k : Nat) (a b : Value) (X Y Z : Family) : Prop :=
  ∀ j : Int, 0<j → ∃ r : Int, 0<r ∧ ∀ V, Center a b V → Close r Y V → Apart Y V →
    ∀ D : Orientation Y V, Close j (quotient p q l k a b X Y D) Z

theorem hasDerivative (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y) :
    IsDerivative p q l k a b X Y (value p q l k a b X Y) :=
  fun _ J => CompletedSignedQuotientForward0255.atPoint p q l k O C HY HY (.zero ⟨HY.2.1,HY.2.1⟩) J

theorem nonvacuous {a b : Value} {Y : Family} (O : CutAudit.lt a b) (HY : Center a b Y)
    {r : Int} (R : 0<r) :
    ∃ y, InWindow y a b ∧ Center a b (constant y) ∧ Close r Y (constant y) ∧ Apart Y (constant y) ∧
      Nonempty (Orientation Y (constant y)) := by
  obtain ⟨y,W,H,S,C⟩ := LaurentRegularCenter0120.cofinal O HY r R
  have P := (CompletedSignedQuotientForward0255.apartIff HY.1 H.1 HY.2.1 H.2.1).mpr S
  refine ⟨y,W,H,C,P,?_⟩
  obtain ⟨t,L|L⟩ := S
  · exact ⟨.forward ⟨t,L⟩⟩
  · exact ⟨.backward ⟨t,L.2,L.1⟩⟩

/-- A candidate satisfying the same local signed derivative criterion
    agrees with the actual integrand. Cofinal test points are rational,
    although the differentiability criterion applies to arbitrary names. -/
theorem unique (p q : Row) (l k : Nat) {a b : Value} {X Y Z : Family} {s P N : Int}
    (O : CutAudit.lt a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y)
    (D : IsDerivative p q l k a b X Y Z) :
    Agree Z (value p q l k a b X Y) := by
  have H (j : Int) (J : 0<j) : Close j Z (value p q l k a b X Y) := by
    have J2 := mulPos (positive 1) J
    obtain ⟨r,R,E⟩ := D _ J2
    obtain ⟨t,T,F⟩ := hasDerivative p q l k (weak O) C HY _ J2
    obtain ⟨v,_,HV,YV,A,⟨d⟩⟩ := nonvacuous O HY
      (Int.lt_of_lt_of_le R (Int.le_max_left r t))
    have G := ready p q l k (weak O) C HY HV d
    let z := atom 0
    have Z0 := BernsteinLocalMargin2140.rationalCenter (a:=z) (b:=z) (x:=z)
      ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
    have S : Supply (quotient p q l k a b X Y d) :=
      (NamedSecant.quotient HY.1 HY.2.1 Z0.1 Z0.2.1 HV.1 HV.2.1 G.1 G.2 A).1
    exact NamedContinuity.join S
      (NamedContinuity.reverse (E _ HV (NamedContinuity.clip R (Int.le_max_left r t) YV) A d))
      (F _ HV (NamedContinuity.clip T (Int.le_max_right r t) YV) A d)
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := H j J
  · exact ⟨n,fun v w V W => (N v w V W).2⟩
  · exact ⟨n,fun v w V W => (N w v W V).1⟩

#print axioms hasDerivative
#print axioms nonvacuous
#print axioms unique
end CoefficientPole.SignedPointDerivativeUnique0255
