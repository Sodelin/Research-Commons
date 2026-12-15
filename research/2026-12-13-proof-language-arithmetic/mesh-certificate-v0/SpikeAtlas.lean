import SpikeCalibration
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

-- Finite cover of rational observations; its patches compare secants
-- with each other, never with the proposed derivative graph.
def InCell (X Y A B : Point) (l r : Value) :=
  (¬less A X) ∧ (¬less Y B) ∧ less A B ∧ A.L l ∧ B.U r

abbrev slope (H : Point → Family) (A B : Point) :=
  rate (guess A) (H A) (guess B) (H B)

def Region (H : Point → Family) (X Y : Point) (k : Int) (l r : Value) :=
  ∀ A B C D, InCell X Y A B l r → InCell X Y C D l r →
    Close k (slope H A B) (slope H C D)

def Charts (H : Point → Family) (X Y : Point) :=
  ∀ k : Int, 0<k → ∃ a b, X.L a ∧ Y.U b ∧ TubePatch.Atlas a b (Region H X Y k)

-- Each eligible ordinate need only be a cluster value of local secants.
-- No obligation to approximate with *all* secants, or even anchored ones.
def Cluster (H : Point → Family) (X Y T Z : Point) :=
  ∀ k : Int, 0<k → ∀ l r, T.L l → T.U r →
    ∃ A B, InCell X Y A B l r ∧ Close k (slope H A B) (guess Z)

def Traced (F : Data) (H : Point → Family) (X Y : Point) :=
  ∀ T Z, Tagged X T Y → F T Z → Cluster H X Y T Z

-- Clip outer rational bounds to an ambient rational interval before
-- using the finite cover. Even the endpoints need no rationality.
theorem enclose (a' : X.L a) (b' : Y.U b) (hk : 0<k)
    (l : ¬less A X) (r : ¬less Y B) (o : less A B) (f : Fine k A B) :
    ∃ p q, le a p ∧ lt p q ∧ le q b ∧ (¬Sep k p q) ∧ A.L p ∧ B.U q := by
  obtain ⟨u,v,i,j,h⟩ := f
  have left : ∃ p, le a p ∧ le u p ∧ A.L p := by
    by_cases e : a.v*u.d<u.v*a.d
    · exact ⟨u,weak e,refl _,i⟩
    exact ⟨a,refl _,order e,passL l a'⟩
  have right : ∃ q, le q b ∧ le q v ∧ B.U q := by
    by_cases e : v.v*b.d<b.v*v.d
    · exact ⟨v,weak e,refl _,j⟩
    exact ⟨b,refl _,order e,passU r b'⟩
  obtain ⟨p,p₁,p₂,p₃⟩ := left
  obtain ⟨q,q₁,q₂,q₃⟩ := right
  exact ⟨p,q,p₁,CutAudit.separated B.core (passL (CutHost.asymm o) p₃) q₃,q₁,
    fun z => h (CutMesh.left hk p₂ (CutMesh.right hk q₂ z)),p₃,q₃⟩

def OnCells (F : Data) (H : Point → Family) (X Y : Point) :=
  ∀ k : Int, 0<k → ∃ n, ∀ A B T Z, (¬less A X) → (¬less Y B) →
    less A B → Fine (stage n) A B → Tagged A T B → F T Z →
      Close k (slope H A B) (guess Z)

theorem InCell.supply (h : InCell X Y A B a b) (v : Supported H X Y) :
    Supply (slope H A B) :=
  supplied h.2.2.1 (v A h.1 (CutHost.asymm ((CutHost.cotrans h.2.2.1 Y).resolve_right h.2.1)))
    (v B (CutHost.asymm ((CutHost.cotrans h.2.2.1 X).resolve_left h.1)) h.2.1)

theorem Charts.localize (h : Charts H X Y) (v : Supported H X Y) (c : Traced F H X Y) :
    OnCells F H X Y := by
  intro k hk
  have h' := mulPos (positive 1) hk
  obtain ⟨a,b,p,q,d⟩ := h _ h'
  obtain ⟨m,e,g⟩ := TubePatch.cover d
  obtain ⟨n,j⟩ := oneRep e
  refine ⟨n,?_⟩
  intro A B T Z l r o f t z
  obtain ⟨x,y,w,i,u,sm,ax,by'⟩ := enclose p q e l r o (by rw [j];exact f)
  obtain ⟨s,t',sx,yt,h⟩ := g _ _ w i u sm
  have a₁ := CutAudit.down A.core (weak sx) ax
  have b₁ := CutAudit.up B.core (weak yt) by'
  obtain ⟨C,D,cell,rate⟩ := c T Z
    ⟨fun _ e => t.1 _ (passL l e),fun _ e => t.2 _ (passU r e)⟩ z _ h' s t'
    (t.1 _ a₁) (t.2 _ b₁)
  exact NamedContinuity.join (cell.supply v) (h A B C D ⟨l,r,o,a₁,b₁⟩ cell) rate

theorem OnCells.calibrated (s : OnCells F H X Y) (v : Supported H X Y) : Calibrated F X Y := by
  intro k hk
  obtain ⟨m,d⟩ := s _ (mulPos (positive 1) hk)
  refine ⟨m,?_⟩
  intro A B T C M D l r o f t c u b w
  have h := supplied o (v A l (CutHost.asymm ((CutHost.cotrans o Y).resolve_right r)))
    (v B (CutHost.asymm ((CutHost.cotrans o X).resolve_left l)) r)
  obtain ⟨n,q⟩ := NamedContinuity.join h (NamedContinuity.reverse (d A B T C l r o f t c))
    (d A B M D l r o f u b)
  obtain ⟨x,z,i,j,_,a,b⟩ := outside w n
  exact ⟨x,z,i,j,(q _ _ a b).1⟩

theorem OnCells.sample (s : OnCells F H X Y) (r : Rich F X Y) : Uniform F H X Y := by
  intro k hk
  obtain ⟨m,d⟩ := s _ hk
  refine ⟨m,?_⟩
  intro A B a b o f
  obtain ⟨q,u,v⟩ := o
  obtain ⟨p,pq,l⟩ := A.core.right q u
  obtain ⟨T,Z,w,z,j⟩ := r p q (passU a l) pq (passL b v)
  have t : Tagged A T B :=
    ⟨fun _ e => CutAudit.down T.core (weak (CutAudit.separated A.core e l)) w,
     fun _ e => CutAudit.up T.core (weak (CutAudit.separated B.core v e)) z⟩
  exact ⟨T,Z,t,j,d A B T Z a b ⟨q,u,v⟩ f t j⟩

theorem Charts.reverse (h : Charts H X Y) (v : Total H X Y) (c : Traced F H X Y)
    (d : Rich F X Y) (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) := by
  have t : Supported H X Y := fun _ l r => (v _ l r).1
  have s := h.localize t c
  have xb := (CutHost.cotrans o X).resolve_left a
  have xy := (CutHost.cotrans xb Y).resolve_right b
  exact (s.sample d).recover v ((s.calibrated t).iff.mpr ⟨xy,d⟩) a b o

-- Exceptional ordinates may differ by a tolerance plus the full
-- charge at that site. The global finite-subsum bound may itself
-- increase at the next tolerance. No enumeration of real tags.
theorem Charts.perturbed (h : Charts H X Y) (v : Total H X Y) (c : Traced J H X Y)
    (e : Levels F J) (d : Rich F X Y) (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) := by
  have r : Rich J X Y := by
    intro p q l i u
    obtain ⟨T,Z,s,t,g⟩ := d p q l i u
    obtain ⟨W,w⟩ := e.domain ⟨_,g⟩
    exact ⟨T,W,s,t,w⟩
  obtain ⟨w,g⟩ := h.reverse v c r a b o
  obtain ⟨f,_,z,_⟩ := Stack.transfer e (available.mpr ⟨o,d.inside a b⟩) w.2
  exact ⟨f,NamedGraph.trans w.1 z g⟩

#print axioms enclose
#print axioms InCell.supply
#print axioms Charts.localize
#print axioms OnCells.calibrated
#print axioms OnCells.sample
#print axioms Charts.reverse
#print axioms Charts.perturbed
end Secant
end Spike.Stack.Twin
