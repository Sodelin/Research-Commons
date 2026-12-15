import SpikeRoster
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

namespace Roster
variable {l : List Channel}

-- A new path may be purchased for each test. Neither intermediate
-- graphs, hop counts nor individual allocations are fixed in advance.
def Vanish (F J : Data) :=
  ∀ k, ∀ hk : 0<k, ∃ l, Run closed F J l ∧ lt (bill l) (unit hk)

theorem domain (h : Run closed F J l) (z : F T A) : ∃ W, J T W := by
  induction h generalizing A with
  | stop => exact ⟨_,z⟩
  | step e _ ih =>
    obtain ⟨W,w,_⟩ := e _ _ z
    exact ih w

theorem pad_join (h : Pad x y a) (g : Pad y z b) : Pad x z (add a b) := by
  have p := transV h.1 (both g.1 (show le a a from refl _))
  have q := transV g.2 (both h.2 (show le b b from refl _))
  rw [assoc,symV b a] at p
  rw [assoc] at q
  exact ⟨p,q⟩

theorem cost_near (hk : 0<k) (f : Near k x y) : Pad x y (unit hk) := by
  have e : Sep k (atom 0) (unit hk) := by
    dsimp only [RelationalTail.Sep,atom,unit]
    rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,Int.one_mul,Int.one_mul,
      timesComm _ 1,Int.one_mul]
    exact refl _
  have u (x : Value) : Sep k x (add x (unit hk)) := by
    have q := (shiftSep _ _ x _).mpr e
    rw [ze,symV] at q
    exact q
  exact ⟨order (fun h => f.2 (CutMesh.right hk (weak h) (u y))),
    order (fun h => f.1 (CutMesh.right hk (weak h) (u x)))⟩

-- Per late reading: one aggregate invoice and two readout tubes,
-- independent of the finite hop count. No end-graph Cauchy needed.
theorem spend (h : Run core F J l) (e : peak l ≤ stage n) (hj : 0<j)
    (p : j≤stage n) (u : Late (ordinary F X Y) n x) :
    ∃ y, Late (ordinary J X Y) n y ∧
      Pad x y (add (bill l) (add (unit hj) (unit hj))) := by
  obtain ⟨S,m,i,f⟩ := at_stage u
  obtain ⟨R,q,r,c⟩ := trace h e m
  obtain ⟨y,t,v⟩ := TubeDivision.possible (ready q) (positive n)
  obtain ⟨w,g⟩ := r (i+t)
  obtain ⟨a,l'⟩ := RealGrid.supply X w
  obtain ⟨b,r'⟩ := RealGrid.supply Y w
  obtain ⟨x',y',s,o,pad⟩ := g a b l' r'
  rw [paid] at pad
  have p' := inflate pad (c _ _)
  have f' := cost_near hj (RationalProgram.clip hj p (f _ (lower_cutoff (Nat.le_add_right _ _) s)))
  have v' := cost_near hj (RationalProgram.clip hj p (v _ (lower_cutoff (Nat.le_add_left _ _) o)))
  have z := pad_join (pad_join f' p') (show Pad y' y (unit hj) from ⟨v'.2,v'.1⟩)
  rw [symV (unit hj) (bill l),assoc] at z
  exact ⟨y,⟨n,Nat.le_refl _,R,q,t,v⟩,z⟩

-- Only strict room between the target and the actual bill is needed.
-- The precision j pays for both end tubes and one terminal Cauchy test.
theorem reserve (u : lt a b) : ∃ j, ∃ hj : 0<j,
    lt (add (add a (add (unit hj) (unit hj))) (unit hj)) b := by
  let m := a.d*b.d
  have hm := mulPos a.pos b.pos
  have h := mulPos (positive 1) hm
  have h' := mulPos (positive 1) h
  let j := stage (2*(2*m)).toNat
  have hj : 0<j := positive _
  have e : lt (unit hj) (unit h') := by
    dsimp only [lt,unit]
    rw [Int.one_mul,Int.one_mul]
    exact Stair.next _
  have v := (Dust.affordable_zero h').mp e
  have w := add_small v v
  rw [ze] at w
  have i := rightScale h (show (1:Int) ≤ 2 from by decide)
  rw [Int.one_mul] at i
  have z := add_small w ((Dust.affordable_zero h).mp
    (TubePatch.smaller e (by dsimp only [le,unit];rw [Int.one_mul,Int.one_mul];exact i)))
  rw [ze] at z
  refine ⟨_,hj,?_⟩
  rw [assoc a,symV a]
  unfold lt
  apply Decidable.byContradiction
  intro f
  apply z
  apply (shiftSep _ _ a _).mp
  rw [ze]
  exact CutMesh.right hm (order f) (stage_gap u)

theorem under (h : Run closed F J l) (u : lt (bill l) d)
    (c : RelationalTail.Cauchy (ordinary J X Y)) :
    ∃ n r, lt r d ∧ ∀ x y, Late (ordinary F X Y) n x → Late (ordinary J X Y) n y →
      Pad x y r := by
  obtain ⟨t,m,_,f⟩ := compile h u
  obtain ⟨j,hj,q⟩ := reserve f
  obtain ⟨i,a⟩ := c _ hj
  let b := (peak t).toNat+j.toNat
  have e := tri (weak (Stair.next (peak t))) (TubeFTC.stageLe
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right b i)))
  have g := tri (weak (Stair.next j)) (TubeFTC.stageLe
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right b i)))
  refine ⟨b+i,_,q,?_⟩
  intro x y v w
  obtain ⟨z,r,s⟩ := spend m e hj g v
  have y' := lower_cutoff (Nat.le_add_left _ _) w
  have z' := lower_cutoff (Nat.le_add_left _ _) r
  exact pad_join s (cost_near hj ⟨a _ _ y' z',a _ _ z' y'⟩)

theorem Vanish.transfer (g : Vanish F J) (v : RelationalTail.Cauchy (ordinary J X Y)) :
    Agree (ordinary F X Y) (ordinary J X Y) := by
  have h (k : Int) (hk : 0<k) : Close k (ordinary F X Y) (ordinary J X Y) := by
    obtain ⟨l,p,e⟩ := g _ hk
    obtain ⟨n,_,u,f⟩ := under p e v
    refine ⟨n,?_⟩
    intro x y a b
    exact negligible hk u (f _ _ a b)
  constructor <;> intro k hk <;> obtain ⟨n,f⟩ := h k hk
  · exact ⟨n,fun _ _ u t => (f _ _ u t).2⟩
  exact ⟨n,fun _ _ u t => (f _ _ t u).1⟩

open Marks (active activate)

theorem Vanish.reverse (h : Charts H X Y) (v : Total H X Y)
    (g : Vanish (active F X Y) (Cluster H X Y)) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) := by
  have r : Rich (Cluster H X Y) X Y := by
    obtain ⟨_,f,_⟩ := g _ (positive 0)
    intro p q l j u
    obtain ⟨T,Z,p',q',z⟩ := d _ _ l j u
    obtain ⟨W,w⟩ := domain f (T:=T) (A:=Z) ⟨⟨fun _ e => CutAudit.down T.core (weak (CutAudit.separated X.core e l)) p',
      fun _ e => CutAudit.up T.core (weak (CutAudit.separated Y.core u e)) q'⟩,z⟩
    exact ⟨T,W,p',q',w⟩
  obtain ⟨w,t⟩ := h.reverse v (fun _ _ _ f => f) r a b o
  have f := g.transfer w.2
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

#print axioms domain
#print axioms pad_join
#print axioms cost_near
#print axioms spend
#print axioms reserve
#print axioms under
#print axioms Vanish.transfer
#print axioms Vanish.reverse
end Roster
end Strip
end Secant
end Spike.Stack.Twin
