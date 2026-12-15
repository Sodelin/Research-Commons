import SpikeUnbound
import TubeLock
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
variable {B₀ : Nat → Prop} {s : Nat → Value}

-- Responses can depend on the entire ordered pair, and may include equality.
-- No deadline, stability, or separate completeness of either channel.
structure Pulse (T : Point) where
  left : Value → Value → Nat → Bool
  right : Value → Value → Nat → Bool
  l : ∀ p q, lt p q → ∀ n, left p q n=true → ¬ T.U p
  r : ∀ p q, lt p q → ∀ n, right p q n=true → ¬ T.L q
  live : ∀ p q, lt p q → ∃ n, left p q n=true ∨ right p q n=true

def soft (d : Pulse T) (p q : Value) (h : lt p q) : PSum (¬T.U p) (¬T.L q) :=
  let t := locate (P:=fun n => d.left p q n=true ∨ d.right p q n=true)
    (fun _ => inferInstance) (d.live p q h)
  if e : d.left p q t.val=true then .inl (d.l p q h _ e)
  else .inr (d.r p q h _ (t.property.resolve_left e))

def sharpen (d : Pulse T) : Locator T := by
  intro p q h
  have a := TubePatch.middle h
  have b := TubePatch.middle a.2
  exact match soft d _ _ b.1 with
    | .inl l => .inl ((T.core.locate _ _ a.1).resolve_right l)
    | .inr r => .inr ((T.core.locate _ _ b.2).resolve_left r)

def Pulse.read (d : Pulse T) : {s : Nat → Value // Tape T s} :=
  ⟨_,automatic_spec (sharpen d)⟩

def Tests.shrink (d : Tests T) : Pulse T where
  left p _ := d.left p
  right _ q := d.right q
  l p _ _ n h := T.core.apart _ ((d.lower p).mpr ⟨n,h⟩)
  r _ q _ n h v := T.core.apart _ v ((d.upper q).mpr ⟨n,h⟩)
  live p q h := by
    rcases T.core.locate _ _ h with a | b
    · obtain ⟨n,l⟩ := (d.lower p).mp a
      exact ⟨n,.inl l⟩
    obtain ⟨n,r⟩ := (d.upper q).mp b
    exact ⟨n,.inr r⟩

def Pulse.tests (d : Pulse T) : Tests T := enumerate d.read.property

theorem pulse_cost :
    (∀ T, T.L lo → T.U hi → Pulse T → ∃ Z, FromLeft step lo hi T Z) ↔ DataLPO := by
  apply Iff.trans _ tests_cost
  exact ⟨fun h _ l r t => h _ l r t.shrink,fun h _ l r t => h _ l r t.tests⟩


-- The same strict lower threshold may stay forever silent for one pair
-- and pulse for another. Both channels can also certify equality.
private def compareQ (p q : Value) := p.v*q.d < q.v*p.d
private instance (p q : Value) : Decidable (compareQ p q) := by
  unfold compareQ
  exact inferInstance

def intermittent : Pulse (rat zero) where
  left p q _ := decide (¬compareQ zero p ∧ (compareQ q hi ∨ compareQ q zero))
  right p q _ := decide (¬compareQ q zero ∧
    (¬compareQ p zero ∨ ¬compareQ q hi ∨ ¬compareQ zero q))
  l p q _ _ h := (@of_decide_eq_true (¬compareQ zero p ∧ (compareQ q hi ∨ compareQ q zero)) _ h).1
  r p q _ _ h := (@of_decide_eq_true (¬compareQ q zero ∧
    (¬compareQ p zero ∨ ¬compareQ q hi ∨ ¬compareQ zero q)) _ h).1
  live p q h := by
    refine ⟨0,?_⟩
    by_cases s : compareQ q zero
    · have a := CutAudit.down (rat zero).core (weak h) (show (rat zero).L q from s)
      exact .inl (decide_eq_true ⟨(rat zero).core.apart _ a,.inr s⟩)
    by_cases b : compareQ p zero
    · by_cases t : compareQ q hi
      · exact .inl (decide_eq_true ⟨noLt (weak b),.inl t⟩)
      exact .inr (decide_eq_true ⟨s,.inr (.inl t)⟩)
    exact .inr (decide_eq_true ⟨s,.inl b⟩)

theorem contrast :
    (∀ n, intermittent.left lo hi n=false) ∧ (rat zero).L lo ∧
    intermittent.left lo one 0=true ∧ intermittent.left zero one 0=true ∧
    intermittent.right lo zero 0=true ∧ ¬(rat zero).L zero ∧ ¬(rat zero).U zero := by
  exact ⟨fun _ => rfl, show lt lo zero by unfold lt; decide, rfl,rfl,rfl,
    noLt (refl _),noLt (refl _)⟩

#eval let v := intermittent.read.val 3; (v.v,v.d)
#print axioms soft
#print axioms sharpen
#print axioms Pulse.read
#print axioms Tests.shrink
#print axioms Pulse.tests
#print axioms pulse_cost
#print axioms intermittent
#print axioms contrast
end Binary
end Stair
end Twin
end Spike.Stack
