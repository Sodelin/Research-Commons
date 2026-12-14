import TubeUniqueness
import TubeLock
set_option autoImplicit false
namespace TubePatch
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

-- Local non-centred secants at every represented point. Different
-- precisions may even use different witnesses at the same point.
def Pointwise (P : Value → Family) (a b : Value) :=
  ∀ T, Inside a b T → ∀ k : Int, 0<k →
   ∃ p q, T.L p ∧ T.U q ∧ Patch P a b k p q

-- Optional compactness route. The finite-atlas theorem below does not
-- use this rule. Only one Bar for the ambient interval is needed.
theorem from_bar (ab : le a b) (s : Total P a b) (h : Anchored P H a b)
    (w : Pointwise P a b) (bar : GaugeBar.Bar a b) : Secants P H a b := by
  intro k hk
  have dk : 0<2*(2*k) := mulPos (positive 1) (mulPos (positive 1) hk)
  have f : LebesgueMargin.Local a b (Hits (Patch P a b (2*(2*k)))) := by
    intro L U c l r
    obtain ⟨p,hp⟩ := (rat a).left
    obtain ⟨q,hq⟩ := (rat b).right
    let T : Point := ⟨L,U,c,⟨p,l _ hp⟩,⟨q,r _ hq⟩⟩
    obtain ⟨u,v,g,j,t⟩ := w T ⟨l,r⟩ _ dk
    exact ⟨u,v,g,j,fun _ _ _ _ a _ _ b => ⟨u,v,a,b,t⟩⟩
  obtain ⟨m,d,e⟩ := LebesgueMargin.number ab bar f
  refine ⟨m,d,localize s h hk ?_⟩
  intro x y ax xy yb sm
  exact e x y ⟨ax,trans (weak xy) yb⟩ ⟨trans ax (weak xy),yb⟩ sm
    (fun j => noLt (weak xy) (RelationalTail.pos d j))

theorem signed_extension (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) : TubeSlope.Extension (changeAt a b P) H a b := by
  have f {T : Point} (i : Inside a b T) : Ready (extension a b P T) :=
    ⟨TubeFTC.supply ab s d c i,TubeFTC.stable_extension ab s d c T⟩
  have l : Inside a b (rat a) := ⟨fun _ e => e,fun _ e => smaller ab (weak e)⟩
  constructor
  · intro X Y i j
    exact ⟨PrimitiveIncrement.supply (f j).1 (f i).1,PrimitiveIncrement.below (f j).2 (f i).2⟩
  · exact fun _ _ i j p => ((TubeSlope.compose (f l) (f i) (f j)).2 p).1
  · intro X i e p
    have g : Span a b (rat a) X := ⟨l.1,CutHost.left.mpr e,i.2⟩
    exact ((TubeFTC.fully_real ab s d c g).2.2.2.2 p).1.symm
  intro X i e p
  have g : Span a b X (rat b) := ⟨i.1,CutHost.right.mpr e,fun _ h => h⟩
  exact ((TubeFTC.fully_real ab s d c g).2.2.2.2 p).1.symm

def Recovery (P : Value → Family) (H : NameGraph) (a b : Value) :=
  Ready (solid H a b (rat a) (rat b)) ∧
  ∀ X Y, Inside a b X → Inside a b Y →
    Ready (changeAt a b P X Y) ∧ Ready (oriented H a b X Y) ∧
    Agree (changeAt a b P X Y) (oriented H a b X Y) ∧
    ∀ p, (Lower (changeAt a b P X Y) p ↔ Lower (oriented H a b X Y) p) ∧
         (Upper (changeAt a b P X Y) p ↔ Upper (oriented H a b X Y) p)

theorem all_pairs (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) : Recovery P H a b := by
  have g : Span a b (rat a) (rat b) := ⟨fun _ h => h,CutHost.embed.mpr ab,fun _ h => h⟩
  have w := TubeSlope.all_windows ab s d c g
  have f := signed_extension ab s d c
  exact ⟨w,fun _ _ i j => ⟨f.ready _ _ i j,TubeSlope.any_pair w i j,
    TubeSlope.uniqueness w f i j⟩⟩

-- No Bar, uniform derivative estimate, supplied integral or selected values.
theorem finite_recovery (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (h : Anchored P H a b) (f : Finite P a b) : Recovery P H a b :=
  all_pairs ab s d (secants s h f)

theorem local_recovery (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (h : Anchored P H a b) (w : Pointwise P a b) (bar : GaugeBar.Bar a b) :
    Recovery P H a b :=
  all_pairs ab s d (from_bar (weak ab) s h w bar)

#print axioms from_bar
#print axioms signed_extension
#print axioms all_pairs
#print axioms finite_recovery
#print axioms local_recovery
end TubePatch
