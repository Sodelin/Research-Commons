import TubeWeak
set_option autoImplicit false
namespace TubeDivision
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}


variable {R : Gauge}

open RationalProgram.Fixed (index optimal)

def weakIntegral (R : Gauge) (X Y : Point) : Family :=
  fun n v => ∃ S, WeakRun R (stage n) X Y S ∧ Tube (stage n) S v

def WeakDivisions (R : Gauge) (X Y : Point) :=
  ∀ n, ∃ i, n≤i ∧ ∃ S, WeakRun R (stage i) X Y S

theorem complete (g : WeakRun R k X Y S) : Ready S := by
  induction g with
  | leaf => exact RealGrid.weight _ _ _
  | join _ _ l r =>
    exact ⟨PiecewiseMesh.supply.mpr ⟨l.1,r.1⟩,PiecewiseMesh.close l.2 r.2⟩

theorem weak_supply (w : WeakDivisions R X Y) : Supply (weakIntegral R X Y) := by
  intro n
  obtain ⟨i,h,S,t⟩ := w n
  obtain ⟨v,u⟩ := possible (complete t) (positive i)
  exact ⟨v,i,h,S,t,u⟩

-- A uniformly chosen cutoff comes from the endpoint Cauchy condition.
-- Thus a negative local ledger suffices; no decision over tag order.
theorem weak_estimate (s : supplied Q a b) (c : Respect Q a b)
    (d : Sound Q R a b) (e : Span a b X Y) (hk : 0<k) :
    Close k (weakIntegral R X Y) (difference (Q Y) (Q X)) := by
  obtain ⟨x,y⟩ := TubeSlope.endpoints e
  have o := PrimitiveIncrement.supply (s Y y).1 (s X x).1
  have dk := mulPos (positive 1) hk
  have dd := mulPos (positive 1) dk
  obtain ⟨j,f⟩ := oneRep dd
  obtain ⟨n,g⟩ := PrimitiveIncrement.below (s Y y).2 (s X x).2 _ dk
  obtain ⟨l,p⟩ := X.left
  obtain ⟨r,q⟩ := Y.right
  obtain ⟨z,i,t⟩ := e.2.1
  have lr := TubePatch.smaller (CutAudit.separated X.core p i)
    (weak (CutAudit.separated Y.core t q))
  let u := index l r (2*(2*k))
  have b' := (optimal lr dd).1.2
  refine ⟨u+j+n,?_⟩
  rintro v w ⟨m,h,S,L,T⟩ hw
  have a' := Nat.le_trans (Nat.le_add_right _ _) h
  have k' := stageLe (Nat.le_trans (Nat.le_add_right _ _) a')
  have z' := stageLe (Nat.le_trans (Nat.le_add_left _ _) a')
  have stable : Ledger Q (stage m) X Y S → Near k v w := by
    intro y'
    obtain ⟨i,r'⟩ := approach y' T p q dk (f.symm ▸ z')
      (tri b' (rightScale (mulPos l.pos r.pos) k'))
    obtain ⟨x,x'⟩ := o (n+i)
    have m' := lower_cutoff (Nat.le_add_right _ _) x'
    have u' := r' _ (lower_cutoff (Nat.le_add_left _ _) x')
    have w' := lower_cutoff (Nat.le_add_left _ _) hw
    exact ⟨fun z => (RelationalTail.split z x).elim u'.1 (g _ _ w' m'),
      fun z => (RelationalTail.split z x).elim (g _ _ m' w') u'.2⟩
  have nn := not_excluded s c d (positive m) e L
  exact ⟨fun bad => nn (fun l => (stable l).1 bad),fun bad => nn (fun l => (stable l).2 bad)⟩

theorem weak_recover (s : supplied Q a b) (c : Respect Q a b)
    (d : Sound Q R a b) (e : Span a b X Y) (w : WeakDivisions R X Y) :
    Ready (weakIntegral R X Y) ∧ Agree (weakIntegral R X Y) (difference (Q Y) (Q X)) ∧
    ∀ p, (Lower (weakIntegral R X Y) p ↔ Lower (difference (Q Y) (Q X)) p) ∧
         (Upper (weakIntegral R X Y) p ↔ Upper (difference (Q Y) (Q X)) p) := by
  obtain ⟨x,y⟩ := TubeSlope.endpoints e
  have b' := PrimitiveIncrement.supply (s Y y).1 (s X x).1
  have p : Agree (weakIntegral R X Y) (difference (Q Y) (Q X)) := by
    constructor <;> intro k hk <;> obtain ⟨n,t⟩ := weak_estimate s c d e hk
    · exact ⟨n,fun _ _ p q => (t _ _ p q).2⟩
    exact ⟨n,fun _ _ p q => (t _ _ q p).1⟩
  have u := weak_supply w
  exact ⟨⟨u,WeakAnchored.through b' p.1 p.2⟩,p,FixedSorted.both u b' p⟩


theorem weak_embed (hk : 0<k) (t : WeakRun (tight R H a b) k X Y S) :
    WeakRun R k X Y S ∧ Solid H a b k X Y S := by
  induction t with
  | leaf z e g h u v =>
    obtain ⟨f,d,c⟩ := g
    have l := rightScale (mulPos (positive 1) (mulPos (positive 1) hk))
      (show (1:Int)≤2 from by decide)
    rw [Int.one_mul] at l
    exact ⟨.leaf z e f h u v,.leaf z (mesh hk (tri l c) u v) e d⟩
  | join _ _ l r => exact ⟨.join l.1 r.1,.join l.2 r.2⟩

theorem weak_ordinary (s : supplied Q a b) (c : Respect Q a b) (d : Sound Q R a b)
    (e : Span a b X Y) (w : WeakDivisions (tight R H a b) X Y)
    (o : Cauchy (solid H a b X Y)) :
    Ready (solid H a b X Y) ∧ Agree (solid H a b X Y) (difference (Q Y) (Q X)) ∧
    ∀ p, (Lower (solid H a b X Y) p ↔ Lower (difference (Q Y) (Q X)) p) ∧
         (Upper (solid H a b X Y) p ↔ Upper (difference (Q Y) (Q X)) p) := by
  have r (n : Nat) : ∃ v, Late (solid H a b X Y) n v ∧ Late (weakIntegral R X Y) n v := by
    obtain ⟨v,i,l,S,g,t⟩ := weak_supply w n
    obtain ⟨u,z⟩ := weak_embed (positive i) g
    exact ⟨v,⟨i,l,S,z,t⟩,⟨i,l,S,u,t⟩⟩
  have q : WeakDivisions R X Y := by
    intro n
    obtain ⟨_,_,i,l,S,t,_⟩ := r n
    exact ⟨i,l,S,t⟩
  obtain ⟨p,g,_⟩ := weak_recover s c d e q
  have f : Supply (solid H a b X Y) := fun n => let ⟨v,l,_⟩ := r n; ⟨v,l⟩
  have j := (RelationalTail.same_iff f p.1 o p.2).mpr (JoinAudit.exact_enough f p.1 o p.2
    (fun n => let ⟨v,l,m⟩ := r n; ⟨v,v,l,m,rfl⟩))
  have h := NamedGraph.trans p.1 j g
  obtain ⟨x,y⟩ := TubeSlope.endpoints e
  have b' := PrimitiveIncrement.supply (s Y y).1 (s X x).1
  exact ⟨⟨f,o⟩,h,FixedSorted.both f b' h⟩

#print axioms complete
#print axioms weak_supply
#print axioms weak_estimate
#print axioms weak_recover
#print axioms weak_embed
#print axioms weak_ordinary
end TubeDivision
