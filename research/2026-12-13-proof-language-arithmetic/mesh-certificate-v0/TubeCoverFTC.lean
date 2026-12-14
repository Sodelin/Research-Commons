import TubeChain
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

variable {c d e : Card} {P' : Card → Prop}

open TubeDivision (Present Sound Coarse weakIntegral tight)
def CoversAt (R : Gauge) (a b : Value) :=
  ∀ n, ∃ i, n≤i ∧ Roster R (stage i) a b

theorem divisions (ab : lt a b) (h : CoversAt R a b) :
    WeakDivisions R (rat a) (rat b) := by
  intro n
  obtain ⟨i,l,t⟩ := h n
  exact ⟨i,l,build ab t⟩

theorem span (ab : lt a b) : Span a b (rat a) (rat b) :=
  ⟨fun _ h => h,CutHost.embed.mpr ab,fun _ h => h⟩

theorem reverse_ftc (ab : lt a b) (s : Present Q a b) (d : Sound Q R a b)
    (g : Coarse R a b) (h : CoversAt R a b) :
    Ready (weakIntegral R (rat a) (rat b)) ∧
    Agree (weakIntegral R (rat a) (rat b)) (difference (Q (rat b)) (Q (rat a))) ∧
    ∀ p, (Lower (weakIntegral R (rat a) (rat b)) p ↔ Lower (difference (Q (rat b)) (Q (rat a))) p) ∧
         (Upper (weakIntegral R (rat a) (rat b)) p ↔ Upper (difference (Q (rat b)) (Q (rat a))) p) :=
  TubeDivision.coarse_recovery s d g (span ab) (divisions ab h)

theorem ordinary_ftc (ab : lt a b) (s : Present Q a b) (d : Sound Q R a b)
    (g : Coarse R a b) (h : CoversAt (tight R H a b) a b)
    (o : Cauchy (solid H a b (rat a) (rat b))) :
    Ready (solid H a b (rat a) (rat b)) ∧
    Agree (solid H a b (rat a) (rat b)) (difference (Q (rat b)) (Q (rat a))) ∧
    ∀ p, (Lower (solid H a b (rat a) (rat b)) p ↔ Lower (difference (Q (rat b)) (Q (rat a))) p) ∧
         (Upper (solid H a b (rat a) (rat b)) p ↔ Upper (difference (Q (rat b)) (Q (rat a))) p) :=
  TubeDivision.coarse_ordinary s d g (span ab) (divisions ab h) o

#print axioms divisions
#print axioms reverse_ftc
#print axioms ordinary_ftc
end TubeAtlas
