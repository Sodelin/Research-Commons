import SpikeSchedule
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

namespace Wire
variable {w : Wire}

variable {v' : Wire} {path : Nat → Nat}

namespace Query

-- An executable address policy. The initial query is 0. On a lower
-- report return to 0; otherwise move on to the index of the next turn.
-- The placeholder stop field is irrelevant: the obstruction below
-- quantifies over all implementations of this policy up to first output.
def router : Query Bool where
  initial := false
  address seen i := if seen then 0 else i
  step _ _ _ _ l _ := l
  stop _ _ := none

def gate : Wire := ⟨fun _ => zero,fun _ => zero,fun _ => true,fun i => decide (i=1)⟩

theorem gate_ok : Gives gate (rat zero) :=
  fun _ => ⟨⟨fun l => ⟨0,l,rfl⟩,fun ⟨_,l,_⟩ => l⟩,
    ⟨fun r => ⟨1,r,rfl⟩,fun ⟨_,r,_⟩ => r⟩⟩

theorem scans (i : Nat) : router.addr blank i=i := by cases i <;> rfl
-- It even hits every single-pulse witness used for blank-path necessity.
theorem visits_needle (j i : Nat) (h : i≤j) : router.addr (dormant j) i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (if (dormant j).l (router.addr (dormant j) i) then 0 else i+1)=i+1
    rw [ih (Nat.le_of_lt h)]
    change (if decide (i=j) then 0 else i+1)=i+1
    rw [decide_eq_false (Nat.ne_of_lt h)]
    rfl

theorem frozen (i : Nat) : router.addr gate i=0 := by cases i <;> rfl

-- Even agreement with the proposed policy only on this particular
-- accepted input and only through the first output is already impossible.
theorem stuck {S₀ : Type} {p₀ : Query S₀} (hk : 0<k) (g : Correct p₀ k)
    (f : First p₀ gate n z) (e : ∀ i, i<n → p₀.addr gate i=router.addr gate i) :
    False := by
  have d := intrinsic.mpr (show ∃ T, Gives gate T from ⟨_,gate_ok⟩)
  have a : ValidBefore (sample gate (p₀.addr gate)) n (point d) :=
    before ⟨fun i => (sound d).1 (p₀.addr gate i),fun i => (sound d).2 (p₀.addr gate i)⟩ n
  have o := lower_bound hk g f a
  unfold Optimal at o
  split at o
  next x y l r =>
    obtain ⟨i,u,t,_⟩ := (extrema _ _).2.1 _ r
    change gate.r (p₀.addr gate i)=true at t
    rw [e i u,frozen] at t
    contradiction
  exact o

def Implements {S₀ : Type} (p₀ : Query S₀) (A : Wire → Nat → Nat) :=
  ∀ w n z, First p₀ w n z → ∀ i, i<n → p₀.addr w i=A w i

theorem not_enough (hk : 0<k) : Covers (router.addr blank) ∧
    ¬∃ S₀ : Type, ∃ p₀ : Query S₀, Implements p₀ router.addr ∧ Correct p₀ k ∧ Total p₀ := by
  refine ⟨fun i => ⟨i,scans i⟩,?_⟩
  rintro ⟨_,p,m,g,t⟩
  obtain ⟨n,z,f⟩ := t gate (intrinsic.mpr ⟨_,gate_ok⟩)
  exact stuck hk g f (m _ _ _ f)

#print axioms gate_ok
#print axioms scans
#print axioms visits_needle
#print axioms frozen
#print axioms stuck
#print axioms not_enough
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
