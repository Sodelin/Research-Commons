import ParametricMesh0230
import CompletedSequenceLimit0155
set_option autoImplicit false
namespace CoefficientPole.UniformMeshCompletion0245
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open MetricChart (Close)
open MovingWindow (Near)
open NamedGraph (Agree)
open SignedOrderCore (positive mulPos)
open CompletedSequenceLimit0155 (name)
open CompletedConvergenceAlias0110 (Converges)

def TracksAt (j : Int) (F G : Family) : Prop :=
  ∃ i : Nat, ∀ k : Nat, i≤k → ∀ u, Late F k u → ∃ v, Late G k v ∧ Near j u v

def UniformTracks (F : Family) (G : Nat → Family) : Prop :=
  ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m → TracksAt j F (G m)

theorem closeOfTracks {j : Int} (J : 0<j) {F G : Family}
    (CG : Cauchy G) (H : TracksAt (2*j) F G) : Close j F G := by
  have J2 := mulPos (positive 1) J
  obtain ⟨r,R⟩ := H
  obtain ⟨s,S⟩ := NamedContinuity.close_of_agree (show Agree G G from ⟨CG,CG⟩) J2
  refine ⟨max r s,fun x y X Y => ?_⟩
  obtain ⟨z,Z,E⟩ := R _ (Nat.le_max_left ..) x X
  exact TubeAtlas.near_join E (S z y (lower_cutoff (Nat.le_max_right ..) Z) (lower_cutoff (Nat.le_max_right ..) Y))

/-- One-way cofinal matching of all actual readings, not merely existence of
    matching triples, suffices for Cauchy of the actual family. -/
theorem cauchy {F : Family} {G : Nat → Family}
    (S : ∀ m, Supply (G m)) (C : ∀ m, Cauchy (G m)) (H : UniformTracks F G) : Cauchy F := by
  intro j J
  have J2 := mulPos (positive 1) J
  have J4 := mulPos (positive 1) J2
  obtain ⟨d,D⟩ := H _ J4
  have A := closeOfTracks J2 (C d) (D d (Nat.le_refl _))
  obtain ⟨n,N⟩ := NamedContinuity.join (S d) A (NamedContinuity.reverse A)
  exact ⟨n,fun x y X Y => (N x y X Y).2⟩

theorem converges {F : Family} {G : Nat → Family}
    (C : ∀ m, Cauchy (G m)) (H : UniformTracks F G) : Converges G F := by
  intro j J
  obtain ⟨d,D⟩ := H _ (mulPos (positive 1) J)
  exact ⟨d,fun m M => NamedContinuity.reverse (closeOfTracks J (C m) (D m M))⟩

theorem uniformCauchy {F : Family} {G : Nat → Family}
    (S : Supply F) (C : ∀ m, Cauchy (G m)) (H : UniformTracks F G) :
    CompletedSequenceLimit0155.UniformCauchy G := by
  intro j J
  obtain ⟨d,D⟩ := converges C H _ (mulPos (positive 1) J)
  exact ⟨d,fun m n M N => NamedContinuity.join S (D m M) (NamedContinuity.reverse (D n N))⟩

theorem complete {F : Family} {G : Nat → Family}
    (SF : Supply F) (S : ∀ m, Supply (G m)) (C : ∀ m, Cauchy (G m)) (H : UniformTracks F G) :
    Cauchy F ∧ Converges G F ∧ Supply (name G) ∧ Cauchy (name G) ∧ Agree (name G) F := by
  have UC := uniformCauchy SF C H
  exact ⟨cauchy S C H,converges C H,CompletedSequenceLimit0155.supply G S C UC,
    CompletedSequenceLimit0155.cauchy G S,CompletedSequenceLimit0155.unique G S C UC (converges C H)⟩

open RationalDensity (Graph)
open WindowOscillation (InWindow)
open FreeSeam (Block)
open ParametricMesh0230 (jointRead)

/-- Same rational center, endpoints and grid. A reader may be independently
    completed on either side, with no synchronization imposed on the limit. -/
def UniformCompare (g : Value → Graph) (f : Nat → Value → Graph) (a b : Value) : Prop :=
  ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m → ∀ x i u v w,
    InWindow x a b → InWindow u a b → InWindow v a b →
    Block (g x) a b i u v w → ∃ z, Block (f m x) a b i u v z ∧ Near j w z

theorem fromGrid {g : Value → Graph} {f : Nat → Value → Graph} {a b : Value} {X U V : Family}
    (H : UniformCompare g f a b) :
    UniformTracks (jointRead g a b X U V) (fun m => jointRead (f m) a b X U V) := by
  intro j J
  obtain ⟨d,D⟩ := H j J
  refine ⟨d,fun m M => ⟨0,fun k _ w W => ?_⟩⟩
  obtain ⟨i,IK,x,u,v,WX,WU,WV,CX,CU,CV,UV,B⟩ := W
  obtain ⟨z,Z,E⟩ := D m M x _ u v w WX WU WV B
  exact ⟨z,⟨i,IK,x,u,v,WX,WU,WV,CX,CU,CV,UV,Z⟩,E⟩

#print axioms complete
#print axioms fromGrid
end CoefficientPole.UniformMeshCompletion0245
