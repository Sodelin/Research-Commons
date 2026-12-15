import SpikePatch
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

-- A threshold is uniform over the subwindows of interest. The eligible
-- tag may vary freely with the subwindow AND the requested accuracy.
def Samples (F : Data) (H : Point → Family) (X Y : Point) (k : Int) (m : Nat) :=
  ∀ A B, (¬less A X) → (¬less Y B) → less A B → Fine (stage m) A B →
    ∃ T Z, Tagged A T B ∧ F T Z ∧ Close k (rate (guess A) (H A) (guess B) (H B)) (guess Z)

theorem Samples.patch (s : Samples F H X Y k m) (v : Total H X Y)
    (h : Mesh F (stage m) A B S) (a : ¬less A X) (b : ¬less Y B) :
    Patch F H k A B := by
  induction h with
  | @leaf A B T Z o f t z =>
    obtain ⟨_,_,i,j,e⟩ := s A B a b o f
    have u := v A a (CutHost.asymm ((CutHost.cotrans o Y).resolve_right b))
    have w := v B (CutHost.asymm ((CutHost.cotrans o X).resolve_left a)) b
    obtain ⟨p,q,l,r,d⟩ := f
    exact .leaf o ⟨p,q,l,r,fun g => d (tri g
      (rightScale ((gap _ _).mp (RelationalTail.pos (positive 0) g)) (positive m)))⟩ u w i j e
  | @join A M B L R e f u v =>
    have g := (CutHost.cotrans (ordered e) X).resolve_left a
    have j := (CutHost.cotrans (ordered f) Y).resolve_right b
    exact .join (u a (CutHost.asymm j)) (v (CutHost.asymm g) b)

def Uniform (F : Data) (H : Point → Family) (X Y : Point) :=
  ∀ k : Int, 0<k → ∃ m, Samples F H X Y k m

theorem Uniform.tiles (s : Uniform F H X Y) (v : Total H X Y) (d : Rich F X Y) :
    Tiling F H X Y := by
  intro A B a b o _ k hk
  obtain ⟨m,t⟩ := s k hk
  obtain ⟨_,h⟩ := available.mpr ⟨o,d.inside a b⟩ m
  obtain ⟨_,e,_⟩ := at_stage h
  exact t.patch v e a b

theorem Uniform.recover (s : Uniform F H X Y) (v : Total H X Y) (w : Ready (ordinary F X Y))
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  (s.tiles v (available.mp w.1).2).recover v w a b o


-- A conventional uniform strict derivative estimate (both endpoints
-- close to an eligible center) implies the weaker chosen-tag law above.
def Strong (F : Data) (H : Point → Family) (X Y : Point) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ A B T Z, (¬less A X) → (¬less Y B) →
    less A B → Tagged X T Y → F T Z →
    Close m (guess T) (guess A) → Close m (guess T) (guess B) →
    Close k (rate (guess A) (H A) (guess B) (H B)) (guess Z)

theorem within (hk : 0<k) (f : Fine k A B) (t : Tagged A T B) (u : Tagged A M B) :
    Close k (guess T) (guess M) := by
  obtain ⟨p,q,l,r,d⟩ := f
  obtain ⟨i,a⟩ := RealGrid.left (t.1 _ l)
  obtain ⟨j,b⟩ := RealGrid.right (t.2 _ r)
  obtain ⟨m,c⟩ := RealGrid.left (u.1 _ l)
  obtain ⟨n,e⟩ := RealGrid.right (u.2 _ r)
  refine ⟨(i+j)+(m+n),?_⟩
  intro x y g h
  have z := lower_cutoff (Nat.le_add_right _ _) g
  have w := lower_cutoff (Nat.le_add_left _ _) h
  have px := weak (a _ (lower_cutoff (Nat.le_add_right _ _) z))
  have xq := weak (b _ (lower_cutoff (Nat.le_add_left _ _) z))
  have py := weak (c _ (lower_cutoff (Nat.le_add_right _ _) w))
  have yq := weak (e _ (lower_cutoff (Nat.le_add_left _ _) w))
  exact ⟨fun a => d (CutMesh.left hk px (CutMesh.right hk yq a)),
    fun b => d (CutMesh.left hk py (CutMesh.right hk xq b))⟩

theorem Strong.sample (s : Strong F H X Y) (r : Rich F X Y) : Uniform F H X Y := by
  intro k hk
  obtain ⟨i,hi,d⟩ := s _ hk
  obtain ⟨m,g⟩ := oneRep hi
  refine ⟨m,?_⟩
  intro A B a b o f
  obtain ⟨q,u,v⟩ := o
  obtain ⟨p,pq,l⟩ := A.core.right q u
  obtain ⟨T,Z,w,z,j⟩ := r p q (passU a l) pq (passL b v)
  have t : Tagged A T B :=
    ⟨fun _ e => CutAudit.down T.core (weak (CutAudit.separated A.core e l)) w,
     fun _ e => CutAudit.up T.core (weak (CutAudit.separated B.core v e)) z⟩
  have o : less A B := ⟨q,u,v⟩
  have f' : Fine i A B := by rw [g]; exact f
  exact ⟨T,Z,t,j,d A B T Z a b o ⟨fun _ e => t.1 _ (passL a e),fun _ e => t.2 _ (passU b e)⟩ j
    (within hi f' t ⟨fun _ e => e,fun _ e => passU (CutHost.asymm o) e⟩)
    (within hi f' t ⟨fun _ e => passL (CutHost.asymm o) e,fun _ e => e⟩)⟩

theorem Strong.recover (s : Strong F H X Y) (v : Total H X Y) (w : Ready (ordinary F X Y))
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  (s.sample (available.mp w.1).2).recover v w a b o

#print axioms within
#print axioms Strong.sample
#print axioms Strong.recover
#print axioms Samples.patch
#print axioms Uniform.tiles
#print axioms Uniform.recover
end Secant
end Spike.Stack.Twin
