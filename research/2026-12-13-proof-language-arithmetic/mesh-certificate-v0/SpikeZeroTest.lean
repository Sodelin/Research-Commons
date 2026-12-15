import SpikeThreshold
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey

def Zero (F : Data) (X Y : Point) :=
  Ready (ordinary F X Y) ∧ RationalAnchor.At (ordinary F X Y) (atom 0)

theorem NullZero (w : Null (Marks.active F X Y) flat)
    (s : Supply (ordinary F X Y)) : Zero F X Y := by
  have p : Supply (NamedGraph.constant (atom 0)) := fun n => ⟨_,n,Nat.le_refl _,rfl⟩
  have z := zeroLimit X Y
  have c := WeakAnchored.through p z.1 z.2
  have q : Supply (ordinary flat X Y) := by
    obtain ⟨o,r⟩ := available.mp s
    refine available.mpr ⟨o,?_⟩
    intro a b l i u
    obtain ⟨T,Z,v,e,_⟩ := r _ _ l i u
    exact ⟨T,_,v,e,rfl⟩
  have g := NamedGraph.trans q ((buffer_iff.mpr w).transfer ⟨q,c⟩) z
  have incl {n x} (t : Late (ordinary F X Y) n x) :
      Late (ordinary (Marks.active F X Y) X Y) n x := by
    obtain ⟨i,m,S,u,j⟩ := t
    exact ⟨i,m,S,Marks.activate u (fun e => CutHost.asymm e e) (fun e => CutHost.asymm e e),j⟩
  have h : Agree (ordinary F X Y) (NamedGraph.constant (atom 0)) := by
    constructor
    · intro k hk
      obtain ⟨n,u⟩ := g.1 _ hk
      exact ⟨n,fun _ _ i j => u _ _ (incl i) j⟩
    intro k hk
    obtain ⟨n,u⟩ := g.2 _ hk
    exact ⟨n,fun _ _ i j => u _ _ i (incl j)⟩
  exact ⟨⟨s,WeakAnchored.through p h.1 h.2⟩,ZeroCollapse.exact_zero s h⟩

theorem Profile.suffices (g : Profile F X Y) (n : Nonnegative F X Y)
    (p : 0<d.v) (v : Ceiling F X Y d) (o : less X Y) (r : Rich F X Y) :
    Zero F X Y := NullZero (g.null o n p v) (available.mpr ⟨o,r⟩)

theorem Zero.necessary (z : Zero F X Y)
    (f : ∀ i, ∀ hi : 0<i, Complete F (unit hi) X Y) : Profile F X Y := by
  intro i hi k hk
  apply vanishing (positive 0) (f i hi) _ hk
  intro j hj
  apply (z.2 _).2.mpr
  dsimp only [RelationalTail.lt,atom,unit]
  rw [zeroTimes,Int.one_mul]
  exact positive 0

-- The only use of sweeps in the reverse implication is to supply meshes.
-- The reverse uses no integral, pointwise threshold decision or sampler.
theorem criterion (n : Nonnegative F X Y) (p : 0<d.v) (v : Ceiling F X Y d)
    (f : ∀ i, ∀ hi : 0<i, Complete F (unit hi) X Y) :
    Zero F X Y ↔ Profile F X Y := by
  constructor
  · exact fun z => z.necessary f
  intro g
  have s : Supply (ordinary F X Y) := by
    intro k
    obtain ⟨m,S,e,h⟩ := f _ (positive 0) k
    obtain ⟨x,t⟩ := TubeDivision.possible (ready h.mesh) (positive m)
    exact ⟨x,m,e,S,h.mesh,t⟩
  exact NullZero (g.null (available.mp s).1 n p v) s

#print axioms NullZero
#print axioms Profile.suffices
#print axioms Zero.necessary
#print axioms criterion
end Survey
end Strip
end Secant
end Spike.Stack.Twin
