import SpikeRouter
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

-- The executable loop for a deterministic adaptive machine. Its only
-- termination input is a proof (Prop) of an eventual answer for this wire.
def ReadyAt (p : Query S₀) (w : Wire) (i : Nat) :=
  (p.stop (p.run w i) i).isSome=true

structure Halt (p : Query S₀) (w : Wire) where
  count : Nat
  value : Value
  first : First p w count value

def march {h : ∃ i, ReadyAt p₀ w i} (c : Cursor (ReadyAt p₀ w) h) (s : S₀)
    (good : s=p₀.run w c.index)
    (prior : ∀ i, i<c.index → p₀.stop (p₀.run w i) i=none) : Halt p₀ w :=
  match e : p₀.stop s c.index with
  | some v => ⟨c.index,v,by rw [←good];exact e,prior⟩
  | none =>
    have u : p₀.stop (p₀.run w c.index) c.index=none := by rw [←good];exact e
    have b : ¬ReadyAt p₀ w c.index := by unfold ReadyAt;rw [u];intro v;contradiction
    have t : ∀ i, i<c.index+1 → p₀.stop (p₀.run w i) i=none := by
      intro i v
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with a|a
      · rw [a];exact u
      exact prior _ a
    let j := p₀.address s c.index
    let next := p₀.step s c.index (w.a j) (w.b j) (w.l j) (w.r j)
    have z : next=p₀.run w (c.index+1) := by
      unfold next j
      rw [good]
      rfl
    march (h:=h) ⟨c.index+1,c.access.inv ⟨b,rfl⟩⟩ next z t
termination_by c
decreasing_by exact ⟨b,rfl⟩

def waitFor (h : ∃ i, ReadyAt p₀ w i) : Halt p₀ w :=
  march (h:=h) ⟨0,stops h⟩ p₀.initial rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))

-- Use p as the policy (its original stop field is ignored).
def watch (p : Query S₀) (k : Int) : Query (S₀ × Running) where
  initial := (p.initial,(Protocol.reader k).initial)
  address s i := p.address s.1 i
  step s i a b l r := (p.step s.1 i a b l r,(Protocol.reader k).step s.2 i a b l r)
  stop s i := (Protocol.reader k).stop s.2 i

def record (p : Query S₀) (w : Wire) := sample w (p.addr w)

theorem coupled (p : Query S₀) (w : Wire) (k : Int) (i : Nat) :
    (watch p k).run w i=(p.run w i,summary (record p w) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,ih]
    rfl

theorem preserves (p : Query S₀) (k : Int) : Implements (watch p k) p.addr := by
  intro w n z _ i _
  unfold addr
  rw [coupled]
  rfl

theorem decision (p : Query S₀) (w : Wire) (k : Int) (i : Nat) :
    (watch p k).stop ((watch p k).run w i) i =
      if Optimal k (summary (record p w) i) then some (center (summary (record p w) i)) else none := by
  rw [coupled]
  rfl

theorem watch_safe (p : Query S₀) (hk : 0<k) : Correct (watch p k) k := by
  intro w d n z e
  have g := e.1
  rw [decision] at g
  split at g
  next h =>
    rw [←Option.some.inj g]
    exact midpoint hk h _ (before
      ⟨fun i => (sound d).1 (p.addr w i),fun i => (sound d).2 (p.addr w i)⟩ n)
  contradiction

def Sufficient (p : Query S₀) (k : Int) :=
  ∀ w : Wire, Accepted w → ∃ n, Optimal k (summary (record p w) n)

theorem wakes (g : Sufficient p₀ k) (d : Accepted w) :
    ∃ i, ReadyAt (watch p₀ k) w i := by
  obtain ⟨i,a⟩ := g w d
  refine ⟨i,?_⟩
  unfold ReadyAt
  rw [decision,if_pos a]
  rfl

def answerFor (g : Sufficient p₀ k) (d : Accepted w) : Halt (watch p₀ k) w :=
  waitFor (wakes g d)

theorem watch_total (g : Sufficient p₀ k) : Total (watch p₀ k) :=
  fun _ d => ⟨_,_,(answerFor g d).first⟩

theorem valid (hk : 0<k) (g : Sufficient p₀ k) (d : Accepted w) :
    Tube k (guess (point d)) (answerFor g d).value :=
  watch_safe p₀ hk _ d _ _ (answerFor g d).first

theorem sameSummary (e : ∀ i, i<n → p₁.addr w i=p₀.addr w i) :
    summary (record p₁ w) n=summary (record p₀ w) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [summary,summary,ih (fun j t => e j (Nat.lt_succ_of_lt t))]
    dsimp only [push,record,sample]
    rw [e i (Nat.lt_succ_self _)]

-- Any correct implementation has the same queried extrema as the policy
-- at its own first answer. No post-output behaviour is constrained.
theorem necessary_at (hk : 0<k) (m : Implements p₁ p₀.addr)
    (c : Correct p₁ k) (d : Accepted w) (t : First p₁ w n z) :
    Optimal k (summary (record p₀ w) n) := by
  rw [←sameSummary (m _ _ _ t)]
  exact lower_bound hk c t (before (T:=point d)
    ⟨fun i => (sound d).1 (p₁.addr w i),fun i => (sound d).2 (p₁.addr w i)⟩ n)

theorem adaptive_iff (hk : 0<k) :
    (∃ S : Type, ∃ p : Query S, Implements p p₀.addr ∧ Correct p k ∧ Total p) ↔
    Sufficient p₀ k := by
  constructor
  · rintro ⟨_,p,m,c,t⟩ w d
    obtain ⟨n,z,h⟩ := t w d
    exact ⟨n,necessary_at hk m c d h⟩
  exact fun g => ⟨_,watch p₀ k,preserves _ _,watch_safe _ hk,watch_total g⟩

theorem earliest (hk : 0<k) (g : Sufficient p₀ k) (d : Accepted w)
    (m : Implements p₁ p₀.addr) (c : Correct p₁ k) (t : First p₁ w n z) :
    (answerFor g d).count≤n := by
  apply Nat.le_of_not_lt
  intro h
  have u := (answerFor g d).first.2 n h
  rw [decision,if_pos (necessary_at hk m c d t)] at u
  contradiction

-- A machine can use data already seen to make its next address depend
-- on its first input. For this smoke probe the chosen policy is fixed.
theorem schedule_live (v : Covers path) (k : Int) (hk : 0<k) :
    Sufficient (fixed path k) k :=
  (adaptive_iff hk).mp ⟨_,fixed path k,fun _ _ _ _ _ _ => rfl,safety _ hk,(fixed_iff hk).mpr v⟩

#eval let d := intrinsic.mpr (show ∃ T, Gives (dormant 8) T from ⟨_,resting 8⟩)
      let r := answerFor (schedule_live (visits 2) 7 (by decide)) d
      (r.count,r.value.v,r.value.d)

#print axioms sameSummary
#print axioms necessary_at
#print axioms adaptive_iff
#print axioms earliest
#print axioms schedule_live
#print axioms march
#print axioms waitFor
#print axioms coupled
#print axioms preserves
#print axioms decision
#print axioms watch_safe
#print axioms wakes
#print axioms answerFor
#print axioms watch_total
#print axioms valid
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
