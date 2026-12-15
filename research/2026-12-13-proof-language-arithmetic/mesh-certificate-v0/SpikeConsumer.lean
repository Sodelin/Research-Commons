import SpikeExtrema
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

def ValidBefore (w : Wire) (n : Nat) (T : Point) :=
  (∀ i, i<n → w.l i=true → ¬T.U (w.a i)) ∧
  (∀ j, j<n → w.r j=true → ¬T.L (w.b j))

theorem before (h : Sound w T) (n : Nat) : ValidBefore w n T :=
  ⟨fun i _ => h.1 i,fun j _ => h.2 j⟩

theorem local_bound (hk : 0<k) (l : ¬T.U x) (r : ¬T.L y)
    (narrow : ¬Sep k x y) : Tube k (guess T) x := by
  have xy : le x y := order (fun a => r ((T.core.locate y x a).resolve_right l))
  have low := ((GaugeBalls.interval (t:=x) (x:=x) hk).mpr
    ⟨fun e => noLt (refl _) (RelationalTail.pos hk e),
     fun e => noLt (refl _) (RelationalTail.pos hk e)⟩).1
  have high := ((GaugeBalls.interval (t:=x) (x:=y) hk).mpr
    ⟨fun e => noLt xy (RelationalTail.pos hk e),narrow⟩).2
  obtain ⟨i,u⟩ := RealGrid.left ((T.core.locate _ _ low).resolve_right l)
  obtain ⟨j,v⟩ := RealGrid.right ((T.core.locate _ _ high).resolve_left r)
  refine ⟨i+j,?_⟩
  intro z h
  exact ((GaugeBalls.interval (t:=x) (x:=z) hk).mp
    ⟨u _ (lower_cutoff (Nat.le_add_right _ _) h),
      v _ (lower_cutoff (Nat.le_add_left _ _) h)⟩).symm

def answer (s : Running) := s.lo.getD zero

theorem stable (hk : 0<k) (z : Narrow k (summary w n)) (h : ValidBefore w n T) :
    Tube k (guess T) (answer (summary w n)) := by
  unfold Narrow at z
  cases u : (summary w n).lo with
  | none => rw [u] at z;exact False.elim z
  | some x =>
    cases v : (summary w n).hi with
    | none => rw [u,v] at z;exact False.elim z
    | some y =>
      rw [u,v] at z
      obtain ⟨i,g,l,rfl⟩ := (extrema w n).1.1 _ u
      obtain ⟨j,c,r,rfl⟩ := (extrema w n).2.1 _ v
      unfold answer
      rw [u]
      exact local_bound hk (h.1 i g l) (h.2 j c r) z

-- Erased invariant and accessibility fields. The actual arguments are an
-- index and two optional rational extrema. Only the current row is pushed.
structure Result (w : Wire) (k : Int) where
  count : Nat
  value : Value
  stopped : Narrow k (summary w count)
  first : ∀ i, i<count → ¬Narrow k (summary w i)
  eq : value=answer (summary w count)

def consume {h : ∃ n, Narrow k (summary w n)}
    (c : Cursor (fun n => Narrow k (summary w n)) h) (s : Running)
    (good : s=summary w c.index)
    (prior : ∀ i, i<c.index → ¬Narrow k (summary w i)) : Result w k :=
  if a : Narrow k s then
    ⟨c.index,answer s,good ▸ a,prior,congrArg answer good⟩
  else
    have b : ¬Narrow k (summary w c.index) := fun g => a (good.symm ▸ g)
    have p : ∀ i, i<c.index+1 → ¬Narrow k (summary w i) := by
      intro i u
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with e|e
      · rw [e];exact b
      exact prior _ e
    consume (h:=h) ⟨c.index+1,c.access.inv ⟨b,rfl⟩⟩ (push w c.index s)
      (congrArg (push w c.index) good) p
termination_by c
decreasing_by exact ⟨b,rfl⟩

def once (d : Accepted w) (hk : 0<k) : Result w k :=
  consume (h:=finished d hk) ⟨0,stops (finished d hk)⟩ ⟨none,none⟩ rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))

theorem Result.precise (r : Result w k) (hk : 0<k) (v : ValidBefore w r.count T) :
    Tube k (guess T) r.value := by
  rw [r.eq]
  exact stable hk r.stopped v

def sequential (d : Accepted w) (n : Nat) :=
  (once d (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n))).value

theorem sequential_spec (d : Accepted w) : Tape (point d) (sequential d) :=
  fun n => (once d (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n))).precise
    (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n)) (before (sound d) _)

#eval let d := intrinsic.mpr (show ∃ T, Gives sparse T from ⟨_,sparse_ok⟩); let r := once d (k:=1000) (by decide); (r.count,r.value.v,r.value.d)
#print axioms before
#print axioms local_bound
#print axioms stable
#print axioms consume
#print axioms once
#print axioms Result.precise
#print axioms sequential
#print axioms sequential_spec
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
