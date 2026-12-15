import SpikeTranscript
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

-- Adaptive deterministic access: before each probe its index is a function
-- of arbitrary state and the query count. Stop has the same information.
structure Query (S : Type) extends Protocol S where
  address : S → Nat → Nat

def blank : Wire := ⟨fun _ => zero,fun _ => zero,fun _ => false,fun _ => false⟩
def dormant (i : Nat) : Wire :=
  ⟨fun _ => zero,fun _ => zero,fun j => decide (j=i),fun j => decide (j=i)⟩

theorem resting (i : Nat) : Gives (dormant i) (rat zero) :=
  fun _ => ⟨⟨fun l => ⟨i,l,decide_eq_true rfl⟩,fun ⟨_,l,_⟩ => l⟩,
    ⟨fun r => ⟨i,r,decide_eq_true rfl⟩,fun ⟨_,r,_⟩ => r⟩⟩

namespace Query
variable {S₀ : Type} {p₀ : Query S₀}

def run (p₀ : Query S₀) (w : Wire) : Nat → S₀
  | 0 => p₀.initial
  | i+1 =>
    let s := run p₀ w i
    let j := p₀.address s i
    p₀.step s i (w.a j) (w.b j) (w.l j) (w.r j)

def addr (p₀ : Query S₀) (w : Wire) (i : Nat) := p₀.address (p₀.run w i) i

def First (p₀ : Query S₀) (w : Wire) (n : Nat) (z : Value) :=
  p₀.stop (p₀.run w n) n=some z ∧ ∀ i, i<n → p₀.stop (p₀.run w i) i=none

def Correct (p₀ : Query S₀) (k : Int) :=
  ∀ v : Wire, ∀ d : Accepted v, ∀ n z, First p₀ v n z → Tube k (guess (point d)) z

theorem indistinguishable (p₀ : Query S₀)
    (e : Identical (sample w (p₀.addr w)) (sample v' (p₀.addr w)) n) :
    p₀.run w n=p₀.run v' n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    obtain ⟨a,b,l,r⟩ := e i (Nat.lt_succ_self i)
    dsimp only [sample,addr] at a b l r
    change p₀.step (p₀.run w i) i _ _ _ _=p₀.step (p₀.run v' i) i _ _ _ _
    rw [a,b,l,r,ih (e.restrict (Nat.le_succ _))]

theorem First.transport (s : First p₀ w n z)
    (e : Identical (sample w (p₀.addr w)) (sample v' (p₀.addr w)) n) :
    First p₀ v' n z := by
  constructor
  · rw [←indistinguishable p₀ e]
    exact s.1
  intro i h
  rw [←indistinguishable p₀ (e.restrict (Nat.le_of_lt h))]
  exact s.2 i h

theorem lower_bound (hk : 0<k) (g : Correct p₀ k) (s : First p₀ w n z)
    (v : ValidBefore (sample w (p₀.addr w)) n T) :
    Optimal k (summary (sample w (p₀.addr w)) n) :=
  (minimax hk v).mp ⟨_, (query_test hk).mpr
    (fun a e d => g a d n z (s.transport e))⟩

-- The no-report run need not be an accepted input: correctness is used
-- only after completion to a genuine, accepted wire.
theorem silent (hk : 0<k) (g : Correct p₀ k) : ¬First p₀ blank n z := by
  intro s
  have a : ValidBefore (sample blank (p₀.addr blank)) n (rat zero) :=
    ⟨fun _ _ e => (nomatch e), fun _ _ e => nomatch e⟩
  have o := lower_bound hk g s a
  unfold Optimal at o
  split at o
  next x y l r =>
    obtain ⟨_,_,t,_⟩ := (extrema _ _).1.1 _ l
    contradiction
  exact o

theorem missed_run (hk : 0<k) (g : Correct p₀ k) {j : Nat}
    (skip : ∀ i, i<n → p₀.addr blank i ≠ j) :
    ¬First p₀ (dormant j) n z := by
  have e : Identical (sample blank (p₀.addr blank)) (sample (dormant j) (p₀.addr blank)) n := by
    intro i u
    have t := decide_eq_false (skip i u)
    exact ⟨rfl,rfl,t.symm,t.symm⟩
  intro f
  apply silent (n:=n) (z:=z) hk g
  constructor
  · rw [indistinguishable p₀ e]
    exact f.1
  intro i u
  rw [indistinguishable p₀ (e.restrict (Nat.le_of_lt u))]
  exact f.2 i u

theorem unbounded (hk : 0<k) (g : Correct p₀ k) (N : Nat) :
    ∃ j, Accepted (dormant j) ∧ Gives (dormant j) (rat zero) ∧
      ∀ i, i≤N → ∀ z, ¬First p₀ (dormant j) i z := by
  let j := fresh (p₀.addr blank) N
  refine ⟨j,intrinsic.mpr ⟨_,resting j⟩,resting j,?_⟩
  intro i u z
  exact missed_run hk g (fun t h => Nat.ne_of_lt (missed (Nat.lt_of_lt_of_le h u)))

#print axioms resting
#print axioms indistinguishable
#print axioms First.transport
#print axioms lower_bound
#print axioms silent
#print axioms missed_run
#print axioms unbounded
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
