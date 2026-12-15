import SpikeStripTrace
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

theorem trim (g : Match F J s i) (hi : 0<i) (e : i≤j) : Match F J s j := by
  intro T Z z
  obtain ⟨W,q,h⟩ := g T Z z
  refine ⟨W,q,h.imp_right ?_⟩
  rintro ⟨b,v,⟨l,r,p,t,u,w⟩,d⟩
  exact ⟨b,v,⟨l,r,p,t,tri u (rightScale ((gap _ _).mp (RelationalTail.pos hi u)) e),
    tri w (rightScale ((gap _ _).mp (RelationalTail.pos hi w)) e)⟩,d⟩

theorem negligible (hk : 0<k) (g : lt d (unit hk)) (h : Pad x y d) : Near k x y := by
  have a : ¬Sep k (atom 0) d := by
    intro c
    dsimp only [RelationalTail.Sep,atom] at c
    rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,Int.one_mul,
      timesComm d.v 1,Int.one_mul,timesComm k] at c
    dsimp only [lt,unit] at g
    rw [Int.one_mul] at g
    exact noLt c g
  have f {x y : Value} (p : le y (add x d)) : ¬Sep k x y := by
    intro c
    apply a
    apply (FamilyFTC.shiftSep _ _ x _).mp
    rw [ze,symV d x]
    exact CutMesh.right hk p c
  exact ⟨f h.2,f h.1⟩

-- One estimate for a whole mesh. Each closed cell is charged its
-- actual clipped width. There is no per-tag multiplicity factor.
theorem compare (hk : 0<k) (g : Match F J s i) (hi : 0<i)
    (t : lt (total s) (unit (mulPos (positive 1) (mulPos (positive 1) hk))))
    (e : i ≤ stage n) (j : 2*(2*k) ≤ stage n)
    (p : Late (ordinary F X Y) n x) :
    ∃ y, Late (ordinary J X Y) n y ∧ Near k x y := by
  obtain ⟨S,m,l,f⟩ := at_stage p
  obtain ⟨R,q,r⟩ := trace (positive n) (trim g hi e) m
  obtain ⟨y,i,v⟩ := TubeDivision.possible (ready q) (positive n)
  obtain ⟨u,d⟩ := r (l+i)
  obtain ⟨a,w⟩ := RealGrid.supply X u
  obtain ⟨b,z⟩ := RealGrid.supply Y u
  obtain ⟨a',b',c,g',pad⟩ := d a b w z
  have h := mulPos (positive 1) hk
  have h' := mulPos (positive 1) h
  have j' := rightScale h (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at j'
  have f' := RationalProgram.clip h (tri j' j) (f _ (lower_cutoff (Nat.le_add_right _ _) c))
  have v' := RationalProgram.clip h' j (v _ (lower_cutoff (Nat.le_add_left _ _) g'))
  exact ⟨y,⟨n,Nat.le_refl _,R,q,i,v⟩,Stack.chain f'
    (Stack.chain (negligible h' (TubePatch.larger (budget s a b) t) pad) ⟨v'.2,v'.1⟩)⟩

def Thin (F J : Data) :=
  ∀ k, ∀ hk : 0<k, ∃ s i, 0<i ∧ Match F J s i ∧ lt (total s) (unit hk)

theorem Thin.transfer (g : Thin F J) (v : Ready (ordinary J X Y)) :
    Agree (ordinary F X Y) (ordinary J X Y) := by
  have h (k : Int) (hk : 0<k) : Close k (ordinary F X Y) (ordinary J X Y) := by
    have p := mulPos (positive 1) hk
    have q := mulPos (positive 1) (mulPos (positive 1) p)
    obtain ⟨s,i,l,m,t⟩ := g _ q
    obtain ⟨a,c⟩ := v.2 _ p
    let n := i.toNat + (2*(2*(2*k))).toNat
    have e := tri (weak (Stair.next i)) (TubeFTC.stageLe
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right n a)))
    have j := tri (weak (Stair.next (2*(2*(2*k))))) (TubeFTC.stageLe
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right n a)))
    refine ⟨n+a,?_⟩
    intro x y f o
    obtain ⟨z,u,d⟩ := compare p m l t e j f
    have u' := lower_cutoff (Nat.le_add_left _ _) u
    have o' := lower_cutoff (Nat.le_add_left _ _) o
    exact Stack.chain d ⟨c _ _ o' u',c _ _ u' o'⟩
  constructor <;> intro k hk <;> obtain ⟨n,f⟩ := h k hk
  · exact ⟨n,fun _ _ u t => (f _ _ u t).2⟩
  exact ⟨n,fun _ _ u t => (f _ _ t u).1⟩

open Marks (active activate)

theorem reverse (h : Charts H X Y) (v : Total H X Y)
    (g : Thin (active F X Y) (Cluster H X Y)) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) := by
  have r : Rich (Cluster H X Y) X Y := by
    obtain ⟨_,_,_,f,_⟩ := g _ (positive 0)
    intro p q l j u
    obtain ⟨T,Z,p',q',z⟩ := d _ _ l j u
    obtain ⟨W,w,_⟩ := f T Z ⟨⟨fun _ e => CutAudit.down T.core (weak (CutAudit.separated X.core e l)) p',
      fun _ e => CutAudit.up T.core (weak (CutAudit.separated Y.core u e)) q'⟩,z⟩
    exact ⟨T,W,p',q',w⟩
  obtain ⟨w,t⟩ := h.reverse v (fun _ _ _ f => f) r a b o
  have f := g.transfer w
  have incl {n x} (p : Late (ordinary F A B) n x) :
      Late (ordinary (active F X Y) A B) n x := by
    obtain ⟨i,m,S,u,j⟩ := p
    exact ⟨i,m,S,activate u a b,j⟩
  have f' : Agree (ordinary F A B) (ordinary (Cluster H X Y) A B) := by
    constructor
    · intro k hk
      obtain ⟨n,u⟩ := f.1 _ hk
      exact ⟨n,fun _ _ i j => u _ _ (incl i) j⟩
    intro k hk
    obtain ⟨n,u⟩ := f.2 _ hk
    exact ⟨n,fun _ _ i j => u _ _ i (incl j)⟩
  exact ⟨⟨available.mpr ⟨o,d.inside a b⟩,WeakAnchored.through w.1 f'.1 f'.2⟩,
    NamedGraph.trans w.1 f' t⟩

#print axioms trim
#print axioms negligible
#print axioms compare
#print axioms Thin.transfer
#print axioms reverse
end Strip
end Secant
end Spike.Stack.Twin
