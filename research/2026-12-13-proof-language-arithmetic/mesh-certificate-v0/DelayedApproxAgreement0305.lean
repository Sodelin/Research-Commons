import CofinalMeshAgreement0225
import CompletedAffineMeshScaleRecode0300
set_option autoImplicit false
namespace CoefficientPole.DelayedApproxAgreement0305
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open SignedOrderCore (positive mulPos)
open AdjacentSplice (Same)
open CompletedAffineMeshScale0300 (scale scaleLate)
local notation "M" => RealLinear.mul

/-- Precision and target depth are independently requested. Every late
    source reading must match at that depth, but the mesh sizes, stages
    and arithmetic encodings need not coincide. -/
def DelayedNear (F G : Family) : Prop :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∃ d : Nat, ∀ x, Late F d x →
    ∃ y, Late G n y ∧ Near j x y

theorem close {F G : Family} (CG : Cauchy G) (H : DelayedNear F G)
    {j : Int} (J : 0<j) : Close j F G := by
  have J2 := mulPos (positive 1) J
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree (show Agree G G from ⟨CG,CG⟩) J2
  obtain ⟨d,D⟩ := H _ J2 n
  refine ⟨max n d,fun x y X Y => ?_⟩
  obtain ⟨z,Z,E⟩ := D x (lower_cutoff (Nat.le_max_right n d) X)
  exact TubeAtlas.near_join E (N z y Z (lower_cutoff (Nat.le_max_left n d) Y))

theorem agree {F G : Family} (CG : Cauchy G) (H : DelayedNear F G) : Agree F G := by
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := close CG H J
  · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · exact ⟨n,fun x y X Y => (N y x Y X).1⟩

theorem complete {F G : Family} (SG : Supply G) (CG : Cauchy G) (H : DelayedNear F G) :
    Cauchy F ∧ Agree F G :=
  let A := agree CG H
  ⟨(NamedGraph.trans SG A ⟨A.2,A.1⟩).1,A⟩

theorem exactImplies {F G : Family}
    (H : ∀ n, ∃ d, ∀ x, Late F d x → ∃ y, Late G n y ∧ Same x y) : DelayedNear F G := by
  intro j J n
  obtain ⟨d,D⟩ := H n
  refine ⟨d,fun x X => ?_⟩
  obtain ⟨y,Y,E⟩ := D x X
  exact ⟨y,Y,CanonicalSecant.same_near J E⟩

theorem scaled (s : Value) {F G : Family} (SG : Supply G) (CG : Cauchy G)
    (H : ∀ j : Int, 0<j → ∀ n : Nat, ∃ d : Nat, ∀ x, Late F d x →
      ∃ y, Late G n y ∧ Near j (M s x) y) : Cauchy (scale s F) ∧ Agree (scale s F) G := by
  apply complete SG CG
  intro j J n
  obtain ⟨d,D⟩ := H j J n
  refine ⟨d,fun x X => ?_⟩
  obtain ⟨u,U,rfl⟩ := scaleLate.mp X
  exact D u U

/-- Exact or approximate conversions may be chained while retaining
    independent requested precision and depth. -/
theorem trans {F G H : Family} (A : DelayedNear F G) (B : DelayedNear G H) : DelayedNear F H := by
  intro j J n
  have J2 := mulPos (positive 1) J
  obtain ⟨d,D⟩ := B _ J2 n
  obtain ⟨e,E⟩ := A _ J2 d
  refine ⟨e,fun x X => ?_⟩
  obtain ⟨y,Y,YX⟩ := E x X
  obtain ⟨z,Z,ZY⟩ := D y Y
  exact ⟨z,Z,TubeAtlas.near_join YX ZY⟩

/-- One numerical agreement witness per cutoff also suffices after both
    families have already been proved Cauchy. This is not used to infer
    Cauchy of an otherwise unchecked source. -/
theorem fromCofinal {F G : Family} (CF : Cauchy F) (CG : Cauchy G)
    (H : ∀ j : Int, 0<j → ∀ n : Nat, ∃ x y, Late F n x ∧ Late G n y ∧ Near j x y) : Agree F G := by
  have A (j : Int) (J : 0<j) : Close j F G :=
    CompletedSequenceGeometric0155.closeOfCofinal CF CG J (H _
      (mulPos (positive 1) (mulPos (positive 1) J)))
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := A j J
  · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · exact ⟨n,fun x y X Y => (N y x Y X).1⟩

#print axioms close
#print axioms complete
#print axioms trans
#print axioms fromCofinal
end CoefficientPole.DelayedApproxAgreement0305
