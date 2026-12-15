import SpikeChallenge
import SpikeLatch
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
variable {S₀ S₁ : Type} {p₀ : Query S₀} {p₁ : Query S₁}


namespace Challenge
variable {j₀ : Nat}

-- Use the halting count on the sanitized wire as a *finite* horizon.
-- No totality or consistency is postulated for the original simulation.
def deadline (g : Sufficient p₀ k) (w : Wire) (x : Value) (j : Nat) :=
  (answerFor g (intrinsic.mpr (show ∃ T, Gives (sanitize w x j) T from
    ⟨_,clean w x j⟩))).count

theorem dilemma (g : Sufficient p₀ k) (w : Wire) (x : Value) (j : Nat) :
    let n := deadline g w x j
    (∃ i, i<n ∧ p₀.addr w i=j) ∨
    (∃ i, i<n ∧ Conflict (record p₀ w) x i) ∨
    Optimal k (summary (record p₀ w) n) := by
  let d := intrinsic.mpr (show ∃ T, Gives (sanitize w x j) T from ⟨_,clean w x j⟩)
  exact (either_hit (answerFor g d).first).imp_right (Or.imp_right decisive)

theorem escape (g : Sufficient p₀ k) (j : Nat)
    (v : ValidBefore (record p₀ w) (deadline g w x j) (rat x)) :
    (∃ i, i<deadline g w x j ∧ p₀.addr w i=j) ∨
    Optimal k (summary (record p₀ w) (deadline g w x j)) := by
  rcases dilemma g w x j with h|⟨i,u,⟨l,a⟩|⟨r,b⟩⟩|h
  · exact .inl h
  · exact False.elim (v.1 _ u l a)
  · exact False.elim (v.2 _ u r b)
  exact .inr h

-- Strict threshold comparisons suffice even when x and y are not reduced.
theorem force_hit (h : lt x y) (g : Sufficient p₀ (2*(x.d*y.d))) (j : Nat)
    (a : ValidBefore (record p₀ w) (deadline g w x j) (rat x))
    (b : ValidBefore (record p₀ w) (deadline g w x j) (rat y)) :
    ∃ i, i<deadline g w x j ∧ p₀.addr w i=j := by
  apply (escape g j a).resolve_right
  intro u
  obtain ⟨i,e,⟨l,f⟩|⟨r,f⟩⟩ := strict_probe h u
  · exact a.1 i e f l
  exact b.2 i e f r

theorem rational_hits (u : Universal p₀) (h : lt x y)
    (a : Sound (record p₀ w) (rat x)) (b : Sound (record p₀ w) (rat y)) :
    Covers (p₀.addr w) := by
  intro j
  have k := mulPos (SignedOrderCore.positive 1) (mulPos x.pos y.pos)
  obtain ⟨i,_,e⟩ := force_hit h ((adaptive_iff k).mp (u _ k)) j (before a _) (before b _)
  exact ⟨i,e⟩

theorem between (a : Sound w A) (b : Sound w B)
    (h : A.U x) (e : B.L x) : Sound w (rat x) := by
  constructor
  · exact fun i f z => a.1 i f (CutAudit.up A.core (weak z) h)
  exact fun i f z => b.2 i f (CutAudit.down B.core (weak z) e)

-- Extends to arbitrary strictly apart compatible represented points.
theorem apart_hits (u : Universal p₀) (h : less A B)
    (a : Sound (record p₀ w) A) (b : Sound (record p₀ w) B) : Covers (p₀.addr w) := by
  obtain ⟨p,l,r⟩ := h
  obtain ⟨q,e,f⟩ := B.core.left p r
  exact rational_hits u e (between a b l r) (between a b (CutAudit.up A.core (weak e) l) f)

-- Search the original simulation until the first time address j is due.
-- The termination proof erases; this executable never reads the tie variant.
def monitor (p : Query S₀) (j : Nat) : Query S₀ where
  initial := p.initial
  address := p.address
  step := p.step
  stop s i := if p.address s i=j then some zero else none

theorem matched (p : Query S₀) (w : Wire) (j i : Nat) :
    (monitor p j).run w i = p.run w i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run,ih]; rfl

def firstHit (h : Covers (p₀.addr w)) (j : Nat) :
    {i : Nat // p₀.addr w i=j ∧ ∀ t, t<i → p₀.addr w t≠j} :=
  have s : ∃ i, ReadyAt (monitor p₀ j) w i := by
    obtain ⟨i,e⟩ := h j
    refine ⟨i,?_⟩
    unfold ReadyAt
    rw [matched]
    change (if p₀.addr w i=j then some zero else none).isSome=true
    rw [if_pos e]
    rfl
  let v := waitFor s
  ⟨v.count,by
    constructor
    · have t := v.first.1
      rw [matched] at t
      change (if p₀.addr w v.count=j then some zero else none)=some v.value at t
      split at t
      · assumption
      contradiction
    intro i e b
    have t := v.first.2 i e
    rw [matched] at t
    change (if p₀.addr w i=j then some zero else none)=none at t
    rw [if_pos b] at t
    contradiction⟩

#eval let a : Sound (record latch blank) (rat zero) :=
        ⟨fun _ e => (nomatch e),fun _ e => nomatch e⟩
      let b : Sound (record latch blank) (rat one) :=
        ⟨fun _ e => (nomatch e),fun _ e => nomatch e⟩
      let u := rational_hits latch_all (by unfold lt zero one atom; decide) a b
      ((firstHit u 12).val, deadline ((adaptive_iff (show (0:Int)<2 by decide)).mp
        (latch_all 2 (by decide))) blank zero 12)

#print axioms deadline
#print axioms dilemma
#print axioms escape
#print axioms force_hit
#print axioms rational_hits
#print axioms between
#print axioms apart_hits
#print axioms matched
#print axioms firstHit
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
