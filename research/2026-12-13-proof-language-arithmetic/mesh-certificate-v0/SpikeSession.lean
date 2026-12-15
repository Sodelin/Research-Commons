import SpikeUniversal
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


namespace Session

-- Running data: cursor, original policy state, two optional extrema.
-- The record and the replay of the policy appear only in specifications.
structure Park (p : Query S₀) (w : Wire) where
  index : Nat
  state : S₀ × Running
  valid : state=(p.run w index,summary (record p w) index)

def init (p : Query S₀) (w : Wire) : Park p w :=
  ⟨0,(p.initial,⟨none,none⟩),rfl⟩

def address (a : Park p₀ w) := p₀.address a.state.1 a.index

theorem follows (a : Park p₀ w) : address a=p₀.addr w a.index := by
  unfold address
  rw [a.valid]
  rfl

-- watch.step is independent of precision. Consume one joint row,
-- using it both in the policy update and the extrema update.
def next (a : Park p₀ w) : Park p₀ w :=
  let i := address a
  let u := (watch p₀ 1).step a.state a.index (w.a i) (w.b i) (w.l i) (w.r i)
  ⟨a.index+1,u,by unfold u i; rw [follows,a.valid]; rfl⟩

-- Consecutive policy turns, not necessarily distinct source addresses.
inductive Route (a : Park p₀ w) : Park p₀ w → Prop
  | stay : Route a a
  | more {b : Park p₀ w} : Route a b → Route a (next b)

variable {a₀ a₁ a₂ : Park p₀ w}

theorem Route.le (r : Route a₀ a₁) : a₀.index≤a₁.index := by
  induction r with
  | stay => exact Nat.le_refl _
  | more _ ih => exact Nat.le.step ih

theorem Route.join (r : Route a₀ a₁) (s : Route a₁ a₂) : Route a₀ a₂ := by
  induction s with
  | stay => exact r
  | more _ ih => exact .more ih

structure Served (a : Park p₀ w) (k : Int) where
  out : Park p₀ w
  trace : Route a out
  done : Optimal k out.state.2
  first : ∀ i, a.index≤i → i<out.index → ¬Optimal k (summary (record p₀ w) i)

def runTo {h : ∃ n, Narrow k (summary (record p₀ w) n)} (a : Park p₀ w)
    (c : Cursor (fun n => Narrow k (summary (record p₀ w) n)) h)
    (b : Park p₀ w) (eq : b.index=c.index) (r : Route a b)
    (prior : ∀ i, a.index≤i → i<b.index → ¬Optimal k (summary (record p₀ w) i)) :
    Served a k :=
  if u : Optimal k b.state.2 then
    ⟨b,r,u,prior⟩
  else
    have bad : ¬Optimal k (summary (record p₀ w) b.index) :=
      fun f => u (by rw [b.valid];exact f)
    have no : ¬Narrow k (summary (record p₀ w) c.index) :=
      fun f => bad (enough (eq.symm ▸ f))
    have ps : ∀ i, a.index≤i → i<b.index+1 → ¬Optimal k (summary (record p₀ w) i) := by
      intro i l v
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with e|e
      · rw [e];exact bad
      exact prior _ l e
    runTo (h:=h) a ⟨c.index+1,c.access.inv ⟨no,rfl⟩⟩ (next b)
      (congrArg Nat.succ eq) (.more r) ps
termination_by c
decreasing_by exact ⟨no,rfl⟩

def request (d : Accepted (record p₀ w)) (a : Park p₀ w) (hk : 0<k) : Served a k :=
  runTo (h:=finished d hk) a ⟨a.index,haltAt d hk a.index⟩ a rfl
    .stay (fun _ h l => False.elim (Nat.not_lt_of_le h l))

def Served.output (r : Served a₀ k) := center r.out.state.2

theorem Served.met (r : Served a₀ k) :
    Optimal k (summary (record p₀ w) r.out.index) := by
  have h := r.done
  rw [r.out.valid] at h
  exact h

theorem Served.safe (r : Served a₀ k) (hk : 0<k) :
    Safe (record p₀ w) r.out.index k r.output := by
  unfold Served.output
  rw [r.out.valid]
  exact midpoint hk r.met

theorem Served.original (r : Served a₀ k) (hk : 0<k) (d : Accepted w) :
    Tube k (guess (point d)) r.output :=
  r.safe hk _ (before ⟨fun i => (sound d).1 (p₀.addr w i),
    fun i => (sound d).2 (p₀.addr w i)⟩ _)

theorem Served.reuse (r : Served a₀ k) :
    r.out.index=a₀.index ↔ Optimal k a₀.state.2 := by
  rw [a₀.valid]
  constructor
  · intro h
    have g := r.met
    rw [h] at g
    exact g
  exact fun u => Nat.le_antisymm (Nat.le_of_not_lt
    (fun t => r.first _ (Nat.le_refl _) t u)) r.trace.le

#print axioms follows
#print axioms next
#print axioms Route.le
#print axioms Route.join
#print axioms runTo
#print axioms request
#print axioms Served.met
#print axioms Served.safe
#print axioms Served.original
#print axioms Served.reuse
end Session
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
