import OrderFreeValueCocycle0255
import CompletedSignedQuotientForward0255
set_option autoImplicit false
namespace CoefficientPole.OrderFreeValueFTC0255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper lower_cutoff)
open NamedContinuity (Center join close_of_agree)
open NamedGraph (constant)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open MetricChart (Close)
open OrderFreeValueIntegral0255 (integral complete agreesOriented)
open CompletedOffCenterSecant0215 (value)
open SignedQuotient (rate Apart)
open PrimitiveRate (formed)
open SignedOrderCore (positive mulPos)

theorem signed (p q : Row) (l k : Nat) {a b : Value} {X A Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HA : Center a b A) (HY : Center a b Y)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ U V, Center a b U → Center a b V → Close r Y U → Close r Y V →
      Apart U V →
        let F := rate U (integral p q l k a b X A U) V (integral p q l k a b X A V)
        Supply F ∧ Cauchy F ∧ Close j F (value p q l k a b X Y) := by
  have J2 := mulPos (positive 1) J
  obtain ⟨r,R,Q⟩ := CompletedQuotientForward0250.forward p q l k O C HY J2
  have Z := BernsteinLocalMargin2140.rationalCenter (a:=MovingWindow.atom 0)
    (b:=MovingWindow.atom 0) (x:=MovingWindow.atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have posRate (U V : Family) (HU : Center a b U) (HV : Center a b V)
      (YU : Close r Y U) (YV : Close r Y V) (H : ∃ x, Upper U x ∧ Lower V x) :
      Close j (rate U (integral p q l k a b X A U) V (integral p q l k a b X A V))
        (value p q l k a b X Y) := by
    have F := complete p q l k O C HA HU
    have G := complete p q l k O C HA HV
    have B := CompletedQuotientMesh0245.complete p q l k O C HU HV H
    have A1 := OrderFreeValueCocycle0255.incrementIdentity p q l k O C HA HU HV
    have A2 := agreesOriented p q l k O C HU HV (.forward H)
    have A3 := complete p q l k O C HU HV
    have E := NamedGraph.trans A3.1 A1 A2
    obtain ⟨x,UX,XV⟩ := H
    have S := NamedPositiveWidth.cutoff UX XV
    have T := CompletedIntegralMeans0235.meansAgree HU.1 HV.1 HU.2.1 HV.2.1 F.1 G.1 B.1
      F.2.1 G.2.1 B.2.1 S E
    obtain ⟨n,N'⟩ := join (PrimitiveRate.supply HU.1 Z.1 HV.1 B.1 S)
      (close_of_agree T J2) (Q U V HU HV YU YV ⟨x,UX,XV⟩)
    obtain ⟨i,I⟩ := SignedQuotient.positive S (integral p q l k a b X A U) (integral p q l k a b X A V)
    exact ⟨max n i,fun u v U' V' => N' u v
      (lower_cutoff (Nat.le_max_left n i) ((I _ (Nat.le_max_right n i) _).mp U'))
      (lower_cutoff (Nat.le_max_left n i) V')⟩
  refine ⟨r,R,fun U V HU HV YU YV AP => ?_⟩
  have F := complete p q l k O C HA HU
  have G := complete p q l k O C HA HV
  obtain ⟨FS,FC⟩ := NamedSecant.quotient HU.1 HU.2.1 F.1 F.2.1 HV.1 HV.2.1 G.1 G.2.1 AP
  refine ⟨FS,FC,?_⟩
  obtain ⟨w,H|H⟩ := (CompletedSignedQuotientForward0255.apartIff HU.1 HV.1 HU.2.1 HV.2.1).mp AP
  · exact posRate U V HU HV YU YV ⟨w,H⟩
  · exact NamedContinuity.reverse (SignedQuotient.change_side.mp
      (NamedContinuity.reverse (posRate V U HV HU YV YU ⟨w,H.2,H.1⟩)))

theorem atPoint (p q : Row) (l k : Nat) {a b : Value} {X A Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HA : Center a b A) (HY : Center a b Y)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ V, Center a b V → Close r Y V → Apart Y V →
      Close j (rate Y (integral p q l k a b X A Y) V (integral p q l k a b X A V))
        (value p q l k a b X Y) := by
  obtain ⟨r,R,Q⟩ := signed p q l k O C HA HY J
  exact ⟨r,R,fun V HV YV AP => (Q Y V HY HV
    (close_of_agree ⟨HY.2.1,HY.2.1⟩ R) YV AP).2.2⟩

#print axioms signed
#print axioms atPoint
end CoefficientPole.OrderFreeValueFTC0255
