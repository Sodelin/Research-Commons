import SpikeBinary
import SideCost
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

namespace Binary
variable {E₀ : Nat → Prop}

def site (d : ∀ n, E₀ n ∨ ¬E₀ n) :=
  CutHost.value (CleanCut.cut (RateMarkov.supply d) (RateMarkov.cauchy E₀))

theorem range (d : ∀ n, E₀ n ∨ ¬E₀ n) : Inside zero one (site d) := by
  constructor
  · intro x h
    have p := mulPos x.pos zero.pos
    exact ⟨_,p,0,fun _ a => CutMesh.right p (SideCost.bounded a).1 (stage_gap h)⟩
  intro y h
  have p := mulPos one.pos y.pos
  exact ⟨_,p,0,fun _ a => CutMesh.left p (SideCost.bounded a).2 (stage_gap h)⟩

theorem center (d : ∀ n, E₀ n ∨ ¬E₀ n) : (site d).L lo ∧ (site d).U hi :=
  ⟨(range d).1 lo (show lt lo zero by unfold lt; decide),
    (range d).2 hi (show lt one hi by unfold lt; decide)⟩

theorem event (d : ∀ n, E₀ n ∨ ¬E₀ n) : (site d).L zero ↔ ∃ n, E₀ n := by
  have s := RateMarkov.supply d
  constructor
  · rintro ⟨k,h,n,t⟩
    obtain ⟨x,v⟩ := s n
    have e := RelationalTail.pos h (t _ v)
    rcases v with ⟨_,_,⟨_,rfl⟩|⟨j,_,f,_⟩⟩
    · exact False.elim (noLt (refl _) e)
    exact ⟨j,f.1⟩
  intro e
  obtain ⟨k,h,b⟩ := RateMarkov.event d e
  have g : SignedQuotient.Apart (RateMarkov.signal E₀) (NamedGraph.constant zero) :=
    ⟨k,h,fun h => b (NamedContinuity.reverse h)⟩
  apply ((SignedQuotient.direction s (RateMarkov.cauchy E₀)).mp g).resolve_right
  rintro ⟨j,u,n,t⟩
  obtain ⟨x,v⟩ := s n
  exact noLt (SideCost.bounded v).1 (RelationalTail.pos u (t _ v))

theorem signal_price (d : ∀ n, E₀ n ∨ ¬E₀ n) :
    (∃ Z, FromLeft step lo hi (site d) Z) ↔ (∃ n, E₀ n) ∨ ¬∃ n, E₀ n := by
  apply (price (center d).1 (center d).2).trans
  exact ⟨fun h => h.imp (event d).mp (fun t e => t ((event d).mpr e)),
    fun h => h.imp (event d).mpr (fun t e => t ((event d).mp e))⟩

theorem stream_cost :
    (∀ P : Nat → Prop, ∀ d : ∀ n, P n ∨ ¬P n, ∃ Z, FromLeft step lo hi (site d) Z)
      ↔ SideCost.LPO :=
  ⟨fun h _ d => (signal_price d).mp (h _ d),fun h _ d => (signal_price d).mpr (h _ d)⟩

-- The restricted version promises that a hit is not impossible.
-- Its equivalence is with Markov's principle; no independence claim.
theorem promised_cost :
    (∀ P : Nat → Prop, ∀ d : ∀ n, P n ∨ ¬P n, (¬¬∃ n, P n) →
      ∃ Z, FromLeft step lo hi (site d) Z) ↔ RateMarkov.Markov :=
  ⟨fun h _ d e => ((signal_price d).mp (h _ d e)).resolve_right e,
    fun h _ d e => (signal_price d).mpr (.inl (h _ d e))⟩

theorem all_centers (u : ∀ T, Inside zero one T → ∃ Z, FromLeft step lo hi T Z) :
    SideCost.LPO := stream_cost.mp (fun _ d => u _ (range d))

#print axioms site
#print axioms range
#print axioms center
#print axioms event
#print axioms signal_price
#print axioms stream_cost
#print axioms promised_cost
#print axioms all_centers
end Binary
end Stair
end Twin
end Spike.Stack
