import CompletedQuotientForward0250
import LaurentRegularCenter0120
import RateMarkov
set_option autoImplicit false
namespace CoefficientPole.CompletedSignedQuotientForward0255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Upper Lower Late Sep lower_cutoff mid)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open OrientedJointQuotientFTC0225 (Orientation)
open OrientedValueIntegral0250 (read ready)
open SignedQuotient (rate Apart)
open PrimitiveRate (formed)
open SignedOrderCore (positive mulPos)
open CompletedOffCenterSecant0215 (value)
open WindowOscillation (InWindow)

theorem separator {U V : Family} (SU : Supply U) (SV : Supply V) (CU : Cauchy U) (CV : Cauchy V)
    (H : AnchoredMean.Up U V) : ∃ r, Upper U r ∧ Lower V r := by
  obtain ⟨k,K,j,J⟩ := H
  have K2 := mulPos (positive 1) K
  have K4 := mulPos (positive 1) K2
  obtain ⟨s,S⟩ := CU _ K4
  obtain ⟨t,T⟩ := CV _ K4
  let n := max j (max s t)
  have JN : j≤n := Nat.le_max_left ..
  have SN : s≤n := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have TN : t≤n := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  obtain ⟨u,U0⟩ := SU n
  obtain ⟨v,V0⟩ := SV n
  have M := RelationalTail.halve (J _ _ (lower_cutoff JN U0) (lower_cutoff JN V0))
  refine ⟨mid u v,⟨_,K4,n,fun x X => ?_⟩,⟨_,K4,n,fun y Y => ?_⟩⟩
  · exact (RelationalTail.split M.1 x).resolve_left (S _ _ (lower_cutoff SN X) (lower_cutoff SN U0))
  · exact (RelationalTail.split M.2 y).resolve_right (T _ _ (lower_cutoff TN V0) (lower_cutoff TN Y))

/-- Metric apartness detects one separating cut without giving the
    limit theorem an orientation premise. -/
theorem apartIff {U V : Family} (SU : Supply U) (SV : Supply V) (CU : Cauchy U) (CV : Cauchy V) :
    Apart U V ↔ IsolatedPoleGuard0035.Apart U V := by
  constructor
  · intro A
    rcases SignedCut.side SU CU SV CV A with L|R
    · obtain ⟨r,E,F⟩ := separator SU SV CU CV L
      exact ⟨r,.inl ⟨E,F⟩⟩
    · obtain ⟨r,E,F⟩ := separator SV SU CV CU R
      exact ⟨r,.inr ⟨F,E⟩⟩
  · rintro ⟨r,E|E⟩
    · exact RateMarkov.apart SU SV (.inl (NamedPositiveWidth.cutoff E.1 E.2))
    · exact RateMarkov.apart SU SV (.inr (NamedPositiveWidth.cutoff E.2 E.1))

private theorem positiveClose {U V F G Y : Family} {j : Int}
    (H : AnchoredMean.Up U V) (Q : Close j (formed U F V G) Y) : Close j (rate U F V G) Y := by
  obtain ⟨i,I⟩ := SignedQuotient.positive H F G
  obtain ⟨n,N⟩ := Q
  exact ⟨max i n,fun x y X Y => N x y
    (lower_cutoff (Nat.le_max_right i n) ((I _ (Nat.le_max_left i n) _).mp X))
    (lower_cutoff (Nat.le_max_right i n) Y)⟩

/-- The normalized signed derivative approaches the quotient value with
    no side chosen. Both endpoints may approach Y independently. -/
theorem signed (p q : Row) (l k : Nat) {a b : Value} {X A Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HA : Center a b A) (HY : Center a b Y)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ U V, Center a b U → Center a b V → Close r Y U → Close r Y V →
      Apart U V → ∀ d : Orientation A U, ∀ e : Orientation A V,
        let F := rate U (read p q l k a b X d) V (read p q l k a b X e)
        Supply F ∧ Cauchy F ∧ Close j F (value p q l k a b X Y) := by
  obtain ⟨r,R,Q⟩ := CompletedQuotientForward0250.anchored p q l k O C HA HY J
  refine ⟨r,R,fun U V HU HV YU YV P d e => ?_⟩
  have DU := ready p q l k O C HA HU d
  have EV := ready p q l k O C HA HV e
  obtain ⟨FS,FC⟩ := NamedSecant.quotient HU.1 HU.2.1 DU.1 DU.2 HV.1 HV.2.1 EV.1 EV.2 P
  refine ⟨FS,FC,?_⟩
  obtain ⟨w,H|H⟩ := (apartIff HU.1 HV.1 HU.2.1 HV.2.1).mp P
  · exact positiveClose (NamedPositiveWidth.cutoff H.1 H.2) (Q U V HU HV YU YV d e ⟨w,H⟩)
  · exact NamedContinuity.reverse (SignedQuotient.change_side.mp (NamedContinuity.reverse
      (positiveClose (NamedPositiveWidth.cutoff H.2 H.1) (Q V U HV HU YV YU e d ⟨w,H.2,H.1⟩))))

theorem atPoint (p q : Row) (l k : Nat) {a b : Value} {X A Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HA : Center a b A) (HY : Center a b Y)
    (d : Orientation A Y) {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ V, Center a b V → Close r Y V → Apart Y V →
      ∀ e : Orientation A V, Close j
       (rate Y (read p q l k a b X d) V (read p q l k a b X e)) (value p q l k a b X Y) := by
  obtain ⟨r,R,Q⟩ := signed p q l k O C HA HY J
  exact ⟨r,R,fun V HV YV A e => (Q Y V HY HV
    (NamedContinuity.close_of_agree ⟨HY.2.1,HY.2.1⟩ R) YV A d e).2.2⟩

#print axioms separator
#print axioms apartIff
#print axioms signed
#print axioms atPoint
end CoefficientPole.CompletedSignedQuotientForward0255
