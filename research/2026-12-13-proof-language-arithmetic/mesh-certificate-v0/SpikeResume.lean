import SpikeConsumer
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

-- Once the two active bounds suffice, more rows cannot widen their gap.
theorem persists {m : Nat} (hk : 0<k) (h : Narrow k (summary w n)) (u : n≤m) :
    Narrow k (summary w m) := by
  unfold Narrow at h
  cases l : (summary w n).lo with
  | none => rw [l] at h; exact False.elim h
  | some x =>
    cases r : (summary w n).hi with
    | none => rw [l,r] at h; exact False.elim h
    | some y =>
      rw [l,r] at h
      obtain ⟨i,e,g,rfl⟩ := (extrema w n).1.1 _ l
      obtain ⟨j,t,f,rfl⟩ := (extrema w n).2.1 _ r
      obtain ⟨a,a',a''⟩ := (extrema w m).1.2 i (Nat.lt_of_lt_of_le e u) g
      obtain ⟨b,b',b''⟩ := (extrema w m).2.2 j (Nat.lt_of_lt_of_le t u) f
      unfold Narrow
      rw [a',b']
      exact fun bad => h (CutMesh.left hk a'' (CutMesh.right hk b'' bad))

theorem haltAt (d : Accepted w) (hk : 0<k) (n : Nat) :
    Acc (Next (fun i => Narrow k (summary w i))) n := by
  obtain ⟨m,g⟩ := finished d hk
  have t := persists hk g (Nat.le_add_left m n)
  have b : ∀ j i : Nat, i+j=n+m → Acc (Next (fun a => Narrow k (summary w a))) i := by
    intro j
    induction j with
    | zero =>
      intro i e
      change i=n+m at e
      exact .intro i (fun _ p => False.elim (p.1 (e.symm ▸ t)))
    | succ j ih =>
      intro i e
      refine .intro i ?_
      rintro _ ⟨_,rfl⟩
      apply ih
      rw [Nat.succ_add]
      exact e
  exact b m n rfl

-- The persistent data consist of just the next unread index and two
-- optional rational extrema; summary is a specification in an erased proof.
structure Checkpoint (w : Wire) where
  index : Nat
  state : Running
  valid : state=summary w index

def start (w : Wire) : Checkpoint w := ⟨0,⟨none,none⟩,rfl⟩

def pushNext (s : Checkpoint w) : Checkpoint w :=
  ⟨s.index+1,push w s.index s.state,congrArg (push w s.index) s.valid⟩

-- Exact trace: an empty segment or one read of the next row followed
-- by the rest. Concatenation keeps this no-gap, no-duplicate invariant.
inductive Trace {w : Wire} (a : Checkpoint w) : Checkpoint w → Prop
  | idle : Trace a a
  | step {b : Checkpoint w} : Trace a b → Trace a (pushNext b)

variable {A₀ B₀' C₀ : Checkpoint w}

theorem Trace.monotone (p : Trace A₀ B₀') : A₀.index≤B₀'.index := by
  induction p with
  | idle => exact Nat.le_refl _
  | step _ ih => exact Nat.le.step ih

theorem Trace.follow (p : Trace A₀ B₀') (q : Trace B₀' C₀) : Trace A₀ C₀ := by
  induction q with
  | idle => exact p
  | step _ ih => exact .step ih

structure Reply (a : Checkpoint w) (k : Int) where
  out : Checkpoint w
  trace : Trace a out
  done : Narrow k out.state
  first : ∀ i, a.index≤i → i<out.index → ¬Narrow k (summary w i)

def drive {h : ∃ n, Narrow k (summary w n)} (a : Checkpoint w)
    (c : Cursor (fun n => Narrow k (summary w n)) h) (s : Running)
    (good : s=summary w c.index)
    (path : Trace a ⟨c.index,s,good⟩)
    (prior : ∀ i, a.index≤i → i<c.index → ¬Narrow k (summary w i)) : Reply a k :=
  if u : Narrow k s then
    ⟨⟨_,s,good⟩,path,u,prior⟩
  else
    have b : ¬Narrow k (summary w c.index) := fun g => u (good.symm ▸ g)
    have p : ∀ i, a.index≤i → i<c.index+1 → ¬Narrow k (summary w i) := by
      intro i l v
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with e|e
      · rw [e];exact b
      exact prior _ l e
    drive (h:=h) a ⟨c.index+1,c.access.inv ⟨b,rfl⟩⟩ (push w c.index s)
      (congrArg (push w c.index) good) (.step path) p
termination_by c
decreasing_by exact ⟨b,rfl⟩

def resume (d : Accepted w) (a : Checkpoint w) (hk : 0<k) : Reply a k :=
  drive (h:=finished d hk) a ⟨a.index,haltAt d hk a.index⟩ a.state a.valid
    .idle (fun _ h l => False.elim (Nat.not_lt_of_le h l))

def Reply.output (r : Reply A₀ k) := answer r.out.state

theorem Reply.stable (r : Reply A₀ k) (hk : 0<k) (v : ValidBefore w r.out.index T) :
    Tube k (guess T) r.output := by
  unfold output
  rw [r.out.valid]
  exact Wire.stable hk (r.out.valid ▸ r.done) v

theorem Reply.limit (r : Reply A₀ k) (hk : 0<k) (d : Accepted w) :
    Tube k (guess (point d)) r.output :=
  r.stable hk (before (sound d) _)

-- The resumed cursor is exactly max(input cursor, global first hit).
theorem Reply.cursor (r : Reply A₀ k) (hk : 0<k) (g : Result w k) :
    r.out.index = max A₀.index g.count := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro t
    have h : A₀.index ≤ max A₀.index g.count ∧ g.count ≤ max A₀.index g.count := by
      change A₀.index ≤ (if A₀.index≤g.count then g.count else A₀.index) ∧
        g.count ≤ (if A₀.index≤g.count then g.count else A₀.index)
      split
      next e => exact ⟨e,Nat.le_refl _⟩
      next e => exact ⟨Nat.le_refl _,Nat.le_of_lt (Nat.lt_of_not_le e)⟩
    exact r.first _ h.1 t (persists hk g.stopped h.2)
  have t : g.count≤r.out.index := Nat.le_of_not_lt
    (fun h => g.first _ h (r.out.valid ▸ r.done))
  change (if A₀.index≤g.count then g.count else A₀.index) ≤ r.out.index
  split
  · exact t
  exact r.trace.monotone

theorem Reply.reuse (r : Reply A₀ k) (h : Narrow k A₀.state) :
    r.out.index=A₀.index :=
  Nat.le_antisymm (Nat.le_of_not_lt (fun l =>
    r.first _ (Nat.le_refl _) l (A₀.valid ▸ h))) r.trace.monotone

theorem Reply.coarser (r : Reply A₀ k) (s : Reply r.out j)
    (hj : 0<j) (u : j≤k) : s.out.index=r.out.index := by
  apply s.reuse
  have t := r.done
  unfold Narrow at t ⊢
  split at t
  next =>
    exact fun e => t (tri e (rightScale ((gap _ _).mp (RelationalTail.pos hj e)) u))
  exact False.elim t

#print axioms Reply.coarser
#print axioms persists
#print axioms haltAt
#print axioms pushNext
#print axioms Trace.monotone
#print axioms Trace.follow
#print axioms drive
#print axioms resume
#print axioms Reply.stable
#print axioms Reply.limit
#print axioms Reply.cursor
#print axioms Reply.reuse
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
