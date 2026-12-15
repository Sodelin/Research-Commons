import SpikeSecant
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

-- A finite positive partition, one eligible in-cell tag per leaf.
-- Endpoints and primitive names on different leaves may be read at
-- unrelated depths. No common mesh bound and no cardinality surcharge.
inductive Patch (F : Data) (H : Point → Family) (k : Int) : Point → Point → Prop where
  | leaf {X Y T Z} : less X Y → Fine 1 X Y → Ready (H X) → Ready (H Y) →
      Tagged X T Y → F T Z → Close k (rate (guess X) (H X) (guess Y) (H Y)) (guess Z) →
      Patch F H k X Y
  | join {X M Y} : Patch F H k X M → Patch F H k M Y → Patch F H k X Y

def Proxy (F : Data) (k : Int) : Data :=
  fun T V => ∃ Z, F T Z ∧ Close k (guess V) (guess Z)

theorem increment (s : Ready L) (t : Ready R) : Ready (difference R L) :=
  ⟨PrimitiveIncrement.supply t.1 s.1,PrimitiveIncrement.below t.2 s.2⟩

-- Replace each tag value temporarily by its *actual secant*, so the
-- integral weights telescope without any approximation at all.
theorem Patch.exact (h : Patch F H (2*k) X Y) (hk : 0<k) :
    Ready (H X) ∧ Ready (H Y) ∧ ∃ S, Mesh (Proxy F k) 1 X Y S ∧
      Agree S (difference (H Y) (H X)) := by
  induction h with
  | leaf o f s t a b c =>
    obtain ⟨V,e,g⟩ := exact_score o f s t
    have h := RateGate.quotient (RealGrid.ready _) s (RealGrid.ready _) t
      (RateMarkov.apart (RealGrid.supply _) (RealGrid.supply _) (.inl (WindowRate.wide o)))
    exact ⟨s,t,_,.leaf o f a ⟨_,b,NamedContinuity.join h.1
      (NamedContinuity.close_of_agree e (mulPos (positive 1) hk)) c⟩,g⟩
  | join _ _ l r =>
    obtain ⟨a,b,L,i,e⟩ := l
    obtain ⟨_,c,R,j,t⟩ := r
    have u := increment a b
    have v := increment b c
    have p := (show Dom _ _ from ⟨ready i,u,e.1⟩).sum ⟨ready j,v,t.1⟩
    have q := (show Dom _ _ from ⟨u,ready i,e.2⟩).sum ⟨v,ready j,t.2⟩
    exact ⟨a,c,_,.join i j,NamedGraph.trans p.hi.1 ⟨p.bound,q.bound⟩ (TubeSlope.compose a b c).1⟩

-- Existence of one patch per accuracy is enough; only a single chosen
-- surrogate ordinate is transferred back, at the width of the whole span.
theorem tags (o : less X Y) (f : Fine 1 X Y) (s : ∀ k : Int, 0<k → Patch F H k X Y) :
    LowTag F X Y (difference (H Y) (H X)) ∧ HighTag F X Y (difference (H Y) (H X)) := by
  obtain ⟨l,r,_⟩ := (s _ (mulPos (positive 1) (positive 0))).exact (positive 0)
  have d := increment l r
  constructor
  · intro x u
    obtain ⟨p,t,w⟩ := CleanCut.roundedU d.1 d.2 u
    have hk := mulPos p.pos x.pos
    have hj := mulPos (positive 1) hk
    obtain ⟨_,_,S,h,e⟩ := (s _ (mulPos (positive 1) hj)).exact hj
    obtain ⟨T,V,g,⟨Z,a,c⟩,b⟩ := (mesh_tags h).1 p
      ((FixedSorted.both (ready h).1 d.1 e p).2.mpr w)
    exact ⟨T,Z,g,a,(shadow o f c).upper (RealGrid.weight _ _ _) b hk (stage_gap t)⟩
  intro x u
  obtain ⟨p,t,w⟩ := CleanCut.roundedL d.1 d.2 u
  have hk := mulPos x.pos p.pos
  have hj := mulPos (positive 1) hk
  obtain ⟨_,_,S,h,e⟩ := (s _ (mulPos (positive 1) hj)).exact hj
  obtain ⟨T,V,g,⟨Z,a,c⟩,b⟩ := (mesh_tags h).2 p
    ((FixedSorted.both (ready h).1 d.1 e p).1.mpr w)
  exact ⟨T,Z,g,a,(shadow o f c).lower (RealGrid.weight _ _ _) b hk (stage_gap t)⟩

def Total (H : Point → Family) (X Y : Point) :=
  ∀ A, (¬less A X) → (¬less Y A) → Ready (H A)

def Tiling (F : Data) (H : Point → Family) (X Y : Point) :=
  ∀ A B, (¬less A X) → (¬less Y B) → less A B → Fine 1 A B →
    ∀ k : Int, 0<k → Patch F H k A B

theorem Tiling.trap (h : Tiling F H X Y) (v : Total H X Y) : Trap F H X Y 0 :=
  ⟨v,fun A B l r o f => tags o f (h A B l r o f)⟩

theorem Tiling.recover (h : Tiling F H X Y) (v : Total H X Y) (w : Ready (ordinary F X Y))
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  (h.trap v).compare w a b o

#print axioms increment
#print axioms Patch.exact
#print axioms tags
#print axioms Tiling.trap
#print axioms Tiling.recover
end Secant
end Spike.Stack.Twin
