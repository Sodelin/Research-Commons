import TubeAtlas
import SpikeBudget
import MetricChart
import NamedContinuity
import CutMesh
set_option autoImplicit false
namespace CoefficientPole.LocalTagOscillation0235
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Sep lower_cutoff)
open NamedGraph (constant Agree)
open MetricChart (Close)
open MovingWindow (Near)
open WindowSlope (le)
open WindowOscillation (InWindow)

/-- A single germ of continuity involving rational tags and completed
    ordinate readings; global uniform continuity is not a premise. -/
def At (G : Value → Value → Prop) (a b : Value) (X F : Family) :=
  ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ t w, InWindow t a b → G t w →
    Close m X (constant t) → Close e (constant w) F

/-- The interval between two rational representatives already close to
    a completed name stays in its same strict neighborhood. -/
theorem between {X : Family} {m : Int} (M : 0<m) {y z t : Value}
    (Y : Close m X (constant y)) (Z : Close m X (constant z))
    (YT : le y t) (TZ : le t z) : Close m X (constant t) := by
  obtain ⟨i,I⟩ := Y
  obtain ⟨j,J⟩ := Z
  refine ⟨max i j,?_⟩
  rintro x _ H ⟨_,_,rfl⟩
  have A := I x y (lower_cutoff (Nat.le_max_left ..) H) ⟨i,Nat.le_refl _,rfl⟩
  have B := J x z (lower_cutoff (Nat.le_max_right ..) H) ⟨j,Nat.le_refl _,rfl⟩
  exact ⟨fun E => B.1 (CutMesh.right M TZ E),fun E => A.2 (CutMesh.left M YT E)⟩

/-- The representative of F may be chosen independently after this
    single stage. The local tag's continuity cutoff is never required
    to agree with that stage or with the cutoff of another tag. -/
theorem uniform (G : Value → Value → Prop) {a b : Value} {X F : Family}
    (S : Supply F) (C : Cauchy F) (H : At G a b X F)
    {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∃ n : Nat, ∀ y z t w v, InWindow y a b → InWindow z a b →
      Close m X (constant y) → Close m X (constant z) → le y t → le t z →
      G t w → Late F n v → Near e w v := by
  have E2 := Int.mul_pos (by decide : (0:Int)<2) E
  obtain ⟨m,M,T⟩ := H (2*e) E2
  obtain ⟨n,N⟩ := C (2*e) E2
  refine ⟨m,M,n,fun y z t w v WY WZ CY CZ YT TZ GW V => ?_⟩
  have WT : InWindow t a b := ⟨Spike.Stack.transV WY.1 YT,Spike.Stack.transV TZ WZ.2⟩
  obtain ⟨i,I⟩ := T t w WT GW (between M CY CZ YT TZ)
  obtain ⟨r,R⟩ := S (max i n)
  have rI := lower_cutoff (Nat.le_max_left ..) R
  have rN := lower_cutoff (Nat.le_max_right ..) R
  exact TubeAtlas.near_join (I w r ⟨i,Nat.le_refl _,rfl⟩ rI)
    ⟨N v r V rN,N r v rN V⟩

/-- The existing MetricChart continuity hypothesis is point-local and
    directly supplies the required germ. -/
theorem fromMetric {G : Value → Value → Prop} {a b : Value} {X F : Family}
    (H : MetricChart.Continuous G a b X F) : At G a b X F := by
  intro e E
  obtain ⟨m,M,T⟩ := H e E
  exact ⟨m,M,fun t w WT GW CX =>
    NamedContinuity.reverse (T t w WT.1 WT.2 ⟨t,w,GW,rfl,rfl⟩ CX)⟩


/-- A common anchor works for all near tags even when the tags are
    drawn individually and their own output cutoffs are unbounded. -/
theorem anchor (G : Value → Value → Prop) {a b : Value} {X F : Family}
    (S : Supply F) (C : Cauchy F) (H : At G a b X F)
    {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∃ n : Nat, ∀ t w v, InWindow t a b →
      Close m X (constant t) → G t w → Late F n v → Near e w v := by
  have E2 := Int.mul_pos (by decide : (0:Int)<2) E
  obtain ⟨m,M,T⟩ := H (2*e) E2
  obtain ⟨n,N⟩ := C (2*e) E2
  refine ⟨m,M,n,fun t w v WT CT GW V => ?_⟩
  obtain ⟨i,I⟩ := T t w WT GW CT
  obtain ⟨r,R⟩ := S (max i n)
  have rI := lower_cutoff (Nat.le_max_left ..) R
  have rN := lower_cutoff (Nat.le_max_right ..) R
  exact TubeAtlas.near_join (I w r ⟨i,Nat.le_refl _,rfl⟩ rI)
    ⟨N v r V rN,N r v rN V⟩

theorem constantClose {m : Int} {t z : Value} (E : Near m t z) :
    Close m (constant t) (constant z) := by
  refine ⟨0,?_⟩
  rintro x y ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
  exact E

/-- Nearby off-cell tags (as used by mixed rational meshes) are also
    covered; being within 1/(2*m) of any cell point is enough. -/
theorem offCell (G : Value → Value → Prop) {a b : Value} {X F : Family}
    (S : Supply F) (C : Cauchy F) (H : At G a b X F)
    {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∃ n : Nat, ∀ u t w v, InWindow t a b →
      Close (2*m) X (constant u) → Near (2*m) u t → G t w → Late F n v → Near e w v := by
  obtain ⟨m,M,n,N⟩ := anchor G S C H E
  refine ⟨m,M,n,fun u t w v WT CU UT GW FV => ?_⟩
  have U : Supply (constant u) := fun i => ⟨u,i,Nat.le_refl _,rfl⟩
  exact N t w v WT (NamedContinuity.join U CU (constantClose UT)) GW FV

#print axioms between
#print axioms uniform
#print axioms fromMetric
#print axioms anchor
#print axioms offCell
end CoefficientPole.LocalTagOscillation0235
