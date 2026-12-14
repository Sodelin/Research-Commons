import TubeCoarse
set_option autoImplicit false
namespace TubeAtlas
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



open TubeDivision (WeakRun WeakDivisions Gauge)
open TubePatch (smaller larger)
variable {R : Gauge}

-- Rational closed core, carrying an arbitrary represented tag within.
-- The inverse radius may differ at every core.
structure Card where
  l : Value
  r : Value
  m : Int
  pos : 0<m

variable {c d e : Card}
def twice (h : 0<k) : 0<2*k := mulPos (positive 1) h
def stock (c : Card) := 2*(2*c.m)
theorem pos (c : Card) : 0<stock c := twice (twice c.pos)
def lo (c : Card) := low c.l _ (pos c)
def hi (c : Card) := high c.l _ (pos c)
def Covers (c : Card) (x : Value) := lt (lo c) x ∧ lt x (hi c)
def InCore (c : Card) (x : Value) := le c.l x ∧ le x c.r
def Short (c : Card) := lt c.l c.r ∧ ¬Sep (2*stock c) c.l c.r
def Valid (R : Gauge) (k : Int) (a b : Value) (c : Card) :=
  le a c.l ∧ le c.r b ∧ Short c ∧ ∃ T Z, Inside c.l c.r T ∧ R (2*k) T Z c.m

theorem interval_iff : Covers c x ↔ Near (stock c) x c.l := interval (pos c)

theorem self (h : 0<k) (x : Value) : Near k x x := by
  have z : ¬Sep k x x := fun e => noLt (refl _) (RelationalTail.pos h e)
  exact ⟨z,z⟩

theorem shrink (h : Short c) (x : Value) (w : InCore c x) :
    Near (2*stock c) x c.l :=
  ⟨fun e => noLt w.1 (RelationalTail.pos (twice (pos c)) e),
    fun e => h.2 (CutMesh.right (twice (pos c)) w.2 e)⟩

theorem near_join (l : Near (2*k) x y) (r : Near (2*k) y z) : Near k x z :=
  ⟨fun h => (RelationalTail.split h y).elim l.1 r.1,
    fun h => (RelationalTail.split h y).elim r.2 l.2⟩

theorem lo_lt (c : Card) : lt (lo c) c.l :=
  (interval_iff.mpr (self (pos c) c.l)).1

theorem lt_hi (c : Card) : lt c.l (hi c) :=
  (interval_iff.mpr (self (pos c) c.l)).2

theorem end_lt (h : Short c) : lt c.r (hi c) :=
  (interval_iff.mpr (near_join (shrink h _ ⟨weak h.1,refl _⟩)
    (self (twice (pos c)) _))).2

theorem valid_near (h : Inside c.l c.r T) (s : Short c) (x : Value)
    (g : Covers c x) : Close c.m (guess T) (guess (rat x)) := by
  obtain ⟨p,q,u,v,F⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 (pos c)
  have l := (RealGrid.tests _ _).1.mp u
  have r := (RealGrid.tests _ _).2.mp v
  obtain ⟨w,a,b,i,j,_⟩ := IntrinsicCharts.common (weak s.1) T.core h.1 h.2 l r l r
  have n := near_join (shrink s _ ⟨a,b⟩) (self (twice (pos c)) c.l)
  have t := interval_iff.mp g
  obtain ⟨o,z⟩ := F (guess (rat w)) (RealGrid.lower i) (RealGrid.upper j)
  obtain ⟨y,b'⟩ := (RealGrid.ready (rat x)).2 _ (pos c)
  refine ⟨o+y,?_⟩
  intro m d l' r'
  have g' := z _ _ (lower_cutoff (Nat.le_add_right _ _) l') (RealGrid.fixed _ _)
  have e' := lower_cutoff (Nat.le_add_left _ _) r'
  have u' := RealGrid.fixed x y
  have near : Near (stock c) x d := ⟨b' _ _ e' u',b' _ _ u' e'⟩
  exact near_join (near_join g' n) (near_join (show Near (stock c) c.l x from ⟨t.2,t.1⟩) near)

theorem extend_hi (w : le c.l d.l) (p : d.m ≤ c.m) : le (hi c) (hi d) := by
  apply order
  intro bad
  have g := larger w (lt_hi d)
  have f := interval_iff.mp (show Covers c (hi d) from ⟨smaller (lo_lt c) (weak g),bad⟩)
  have q := scale (positive 1) (scale (positive 1) p)
  have e := RationalProgram.clip (pos d) q f
  have z : Near (stock d) (hi d) d.l :=
    ⟨fun h => noLt (weak (lt_hi d)) (RelationalTail.pos (pos d) h),
      fun h => e.2 (CutMesh.left (pos d) w h)⟩
  exact noLt (refl _) (interval_iff.mpr z).2

theorem extend_lo (w : le c.l d.l) (p : c.m ≤ d.m) : le (lo c) (lo d) := by
  apply order
  intro bad
  have g := smaller (lo_lt c) w
  have f := interval_iff.mp (show Covers d (lo c) from ⟨bad,smaller g (weak (lt_hi d))⟩)
  have q := scale (positive 1) (scale (positive 1) p)
  have e := RationalProgram.clip (pos c) q f
  have z : Near (stock c) (lo c) c.l :=
    ⟨fun h => e.1 (CutMesh.right (pos c) w h),
      fun h => noLt (weak (lo_lt c)) (RelationalTail.pos (pos c) h)⟩
  exact noLt (refl _) (interval_iff.mpr z).1

#print axioms valid_near
#print axioms extend_hi
#print axioms extend_lo
end TubeAtlas
