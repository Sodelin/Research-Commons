import TubeRecode
set_option autoImplicit false
namespace TubeSlope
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

-- Only the lower tests are needed, and only for triangles anchored at a.
def Adds (L R W : Family) :=
  ∀ p, Lower W p ↔ ∃ q r, Lower L q ∧ Lower R r ∧ lt p (add q r)

theorem commute (h : Adds L R W) : Adds R L W := by
  intro p
  apply (h p).trans
  constructor <;> rintro ⟨q,r,g,f,v⟩ <;> exact ⟨r,q,f,g,by rw [sym];exact v⟩

theorem subtract (l : Ready L) (r : Ready R) (w : Ready W) (h : Adds L R W) :
    Agree (difference W L) R := by
  have s := PiecewiseMesh.supply.mpr ⟨l.1,r.1⟩
  have c := PiecewiseMesh.close l.2 r.2
  have u := (RelationalTail.same_iff w.1 s w.2 c).mpr
    (fun p => (h p).trans (PiecewiseMesh.addition s c p).1.symm)
  have e : MovingSeam.Exact L R (pair L R) := by
    intro n
    obtain ⟨x,f⟩ := l.1 n
    obtain ⟨y,g⟩ := r.1 n
    exact ⟨x,y,f,g,assemble f g⟩
  obtain ⟨p,_,g⟩ := PrimitiveIncrement.exact_increment e l.2 r.2 c
  exact NamedGraph.trans p (PrimitiveIncrement.congr u ⟨l.2,l.2⟩) g

theorem cancel_right {F G D : Family}
    (l : Ready L) (r : Ready R) (w : Ready W) (f : Ready F) (g : Ready G) (d : Ready D)
    (h : Adds L R W) (j : Adds F G D) (p : Agree L F) (q : Agree W D) :
    Agree R G := by
  have a' := subtract l r w h
  exact NamedGraph.trans (PrimitiveIncrement.supply w.1 l.1) ⟨a'.2,a'.1⟩
    (NamedGraph.trans (PrimitiveIncrement.supply d.1 f.1)
      (PrimitiveIncrement.congr q p) (subtract f g d j))

-- No normalization, antisymmetry, recoding law, or comparisons between
-- arbitrary strict interior pairs are needed of the candidate.
structure Extension (F : Point → Point → Family) (H : NameGraph) (a b : Value) : Prop where
  ready : ∀ X Y, Inside a b X → Inside a b Y → Ready (F X Y)
  compose : ∀ X Y, Inside a b X → Inside a b Y →
    Adds (F (rat a) X) (F X Y) (F (rat a) Y)
  front : ∀ X, Inside a b X → X.L a → ∀ p,
    Lower (F (rat a) X) p ↔ Lower (solid H a b (rat a) X) p
  back : ∀ X, Inside a b X → X.U b → ∀ p,
    Lower (F X (rat b)) p ↔ Lower (solid H a b X (rat b)) p

variable {F : Point → Point → Family}

private theorem left (w : Ready (solid H a b (rat a) (rat b))) : Inside a b (rat a) :=
  ⟨fun _ h => h,fun _ h => CutAudit.up (rat a).core (weak h) (window w.1)⟩

private theorem right (w : Ready (solid H a b (rat a) (rat b))) : Inside a b (rat b) :=
  ⟨fun _ h => CutAudit.down (rat b).core (weak h) (window w.1),fun _ h => h⟩

theorem canonical (w : Ready (solid H a b (rat a) (rat b))) :
    Extension (oriented H a b) H a b := by
  constructor
  · exact fun _ _ x y => any_pair w x y
  · exact fun _ _ x y p => ((cocycle w (left w) x y).2 p).1
  · exact fun _ x h p => (agreement w ⟨fun _ h => h,CutHost.left.mpr h,x.2⟩ p).1
  exact fun _ x h p => (agreement w ⟨x.1,CutHost.right.mpr h,fun _ h => h⟩ p).1

theorem unique_prefix (w : Ready (solid H a b (rat a) (rat b))) (f : Extension F H a b)
    (x : Inside a b X) : Agree (F (rat a) X) (oriented H a b (rat a) X) := by
  have g := canonical w
  have l := left w
  have r := right w
  have u {Y Z : Point} (y : Inside a b Y) (z : Inside a b Z)
      (p : ∀ t, Lower (F Y Z) t ↔ Lower (oriented H a b Y Z) t) :
      Agree (F Y Z) (oriented H a b Y Z) :=
    let i := f.ready _ _ y z
    let j := g.ready _ _ y z
    (RelationalTail.same_iff i.1 j.1 i.2 j.2).mpr p
  rcases X.core.locate _ _ (window w.1) with a'|b'
  · exact u l x (fun t => (f.front X x a' t).trans (g.front X x a' t).symm)
  exact cancel_right (f.ready _ _ x r) (f.ready _ _ l x) (f.ready _ _ l r)
    (g.ready _ _ x r) (g.ready _ _ l x) (g.ready _ _ l r)
    (commute (f.compose _ _ x r)) (commute (g.compose _ _ x r))
    (u x r (fun t => (f.back X x b' t).trans (g.back X x b' t).symm))
    (u l r (fun t => (f.front _ r (window w.1) t).trans (g.front _ r (window w.1) t).symm))

theorem uniqueness (w : Ready (solid H a b (rat a) (rat b))) (f : Extension F H a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (F X Y) (oriented H a b X Y) ∧
      ∀ p, (Lower (F X Y) p ↔ Lower (oriented H a b X Y) p) ∧
           (Upper (F X Y) p ↔ Upper (oriented H a b X Y) p) := by
  have g := canonical w
  have l := left w
  have p := cancel_right (f.ready _ _ l x) (f.ready _ _ x y) (f.ready _ _ l y)
    (g.ready _ _ l x) (g.ready _ _ x y) (g.ready _ _ l y)
    (f.compose _ _ x y) (g.compose _ _ x y)
    (unique_prefix w f x) (unique_prefix w f y)
  exact ⟨p,FixedSorted.both (f.ready _ _ x y).1 (g.ready _ _ x y).1 p⟩

#print axioms commute
#print axioms subtract
#print axioms cancel_right
#print axioms canonical
#print axioms unique_prefix
#print axioms uniqueness
end TubeSlope
