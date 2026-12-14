import TubeGauge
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

-- A fourfold safety factor simultaneously covers both half-widths
-- and the outward rational rounding needed for RealGrid.Fine.
def tight (R : Gauge) (H : NameGraph) (a b : Value) : Gauge :=
  fun k T Z m => R k T Z m ∧ Exact H a b T Z ∧ 2*(2*k)≤m

theorem mesh (hk : 0<k) (d : 2*(2*k)≤m)
    (u : Close m (guess T) (guess X)) (v : Close m (guess T) (guess Y)) :
    Fine k X Y := by
  have j := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨l,r,p,q,f⟩ := MetricProbe.tight (RealGrid.supply X) (RealGrid.ready X).2 j
  obtain ⟨l',r',p',q',g⟩ := MetricProbe.tight (RealGrid.supply Y) (RealGrid.ready Y).2 j
  obtain ⟨x,lx,xp⟩ := X.core.left _ ((RealGrid.tests _ _).1.mp p)
  obtain ⟨y,yr,yq⟩ := Y.core.right _ ((RealGrid.tests _ _).2.mp q')
  have xr := CutAudit.separated X.core xp ((RealGrid.tests _ _).2.mp q)
  have ly := CutAudit.separated Y.core ((RealGrid.tests _ _).1.mp p') yq
  have a := f (guess (rat x)) (RealGrid.lower lx) (RealGrid.upper xr)
  have b := g (guess (rat y)) (RealGrid.lower ly) (RealGrid.upper yr)
  have c := NamedContinuity.join (RealGrid.supply X) (reverse a)
    (reverse (NamedContinuity.clip j d u))
  have e := NamedContinuity.join (RealGrid.supply Y) (NamedContinuity.clip j d v) b
  obtain ⟨i,t⟩ := NamedContinuity.join (RealGrid.supply T) c e
  exact ⟨x,y,xp,yq,(t _ _ (RealGrid.fixed _ i) (RealGrid.fixed _ i)).1⟩

theorem common (hk : 0<k) (t : Run (tight R H a b) k X Y S) :
    Run R k X Y S ∧ Solid H a b k X Y S := by
  induction t with
  | leaf z e g h u v =>
    obtain ⟨f,d,c⟩ := g
    exact ⟨.leaf z e f h u v,.leaf z (mesh hk c u v) (tagged z e) d⟩
  | join _ _ l r => exact ⟨.join l.1 r.1,.join l.2 r.2⟩

theorem match_rows (n : Nat) (v : Value)
    (w : Late (integral (tight R H a b) X Y) n v) :
    Late (integral R X Y) n v ∧ Late (solid H a b X Y) n v := by
  obtain ⟨i,l,S,r,t⟩ := w
  obtain ⟨f,g⟩ := common (positive i) r
  exact ⟨⟨i,l,S,f,t⟩,⟨i,l,S,g,t⟩⟩

-- Only Cauchy, not prior supply, of the ordinary family is needed.
-- Ordinary supply follows from the cofinal tightened divisions.
theorem agreement (w : Divisions (tight R H a b) X Y)
    (c : Cauchy (solid H a b X Y)) (f : Cauchy (integral R X Y)) :
    Ready (solid H a b X Y) ∧ Ready (integral R X Y) ∧
    Agree (solid H a b X Y) (integral R X Y) := by
  have r (n : Nat) : ∃ v, Late (solid H a b X Y) n v ∧ Late (integral R X Y) n v := by
    obtain ⟨v,t⟩ := supplied_iff.mpr w n
    exact ⟨v,(match_rows _ _ t).2,(match_rows _ _ t).1⟩
  have s : Supply (solid H a b X Y) := fun n => let ⟨v,l,_⟩ := r n; ⟨v,l⟩
  have t : Supply (integral R X Y) := fun n => let ⟨v,_,l⟩ := r n; ⟨v,l⟩
  refine ⟨⟨s,c⟩,⟨t,f⟩,(RelationalTail.same_iff s t c f).mpr (JoinAudit.exact_enough s t c f ?_)⟩
  intro n
  obtain ⟨v,l,q⟩ := r n
  exact ⟨v,v,l,q,rfl⟩

theorem ordinary (s : Present Q a b) (d : Sound Q R a b) (e : Span a b X Y)
    (w : Divisions (tight R H a b) X Y) (c : Cauchy (solid H a b X Y)) :
    Ready (solid H a b X Y) ∧ Ready (difference (Q Y) (Q X)) ∧
    Agree (solid H a b X Y) (difference (Q Y) (Q X)) ∧
    ∀ p, (Lower (solid H a b X Y) p ↔ Lower (difference (Q Y) (Q X)) p) ∧
         (Upper (solid H a b X Y) p ↔ Upper (difference (Q Y) (Q X)) p) := by
  have g : Divisions R X Y := by
    intro n
    obtain ⟨i,z,S,t⟩ := w n
    exact ⟨i,z,S,(common (positive i) t).1⟩
  obtain ⟨u,v,l,_⟩ := recover s d e g
  obtain ⟨m,_,r⟩ := agreement w c u.2
  have h := NamedGraph.trans u.1 r l
  exact ⟨m,v,h,FixedSorted.both m.1 v.1 h⟩

#print axioms mesh
#print axioms common
#print axioms match_rows
#print axioms agreement
#print axioms ordinary
end TubeDivision
