import SpikeMinimax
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

variable {A₀ : Checkpoint w}

instance testOptimal (k : Int) (s : Running) : Decidable (Optimal k s) := by
  unfold Optimal
  split <;> (try unfold Wide) <;> exact inferInstance

-- The previous stopping certificate only supplies an erased termination
-- argument. No simulation of the previous consumer is run.
theorem enough {s : Running} (h : Narrow k s) : Optimal k s := by
  unfold Narrow at h
  unfold Optimal
  split at h
  next x y a b =>
    rw [a,b]
    have p := rightScale (mulPos x.pos y.pos) (show (1:Int)≤2 by decide)
    rw [Int.one_mul] at p
    exact fun e => h (tri p e)
  exact False.elim h

structure OptReply (a : Checkpoint w) (k : Int) where
  out : Checkpoint w
  trace : Trace a out
  done : Optimal k out.state
  first : ∀ i, a.index≤i → i<out.index → ¬Optimal k (summary w i)

def runOpt {h : ∃ n, Narrow k (summary w n)} (a : Checkpoint w)
    (c : Cursor (fun n => Narrow k (summary w n)) h) (s : Running)
    (good : s=summary w c.index)
    (path : Trace a ⟨c.index,s,good⟩)
    (prior : ∀ i, a.index≤i → i<c.index → ¬Optimal k (summary w i)) : OptReply a k :=
  if u : Optimal k s then
    ⟨⟨_,s,good⟩,path,u,prior⟩
  else
    have b : ¬Optimal k (summary w c.index) := fun g => u (good.symm ▸ g)
    have p : ∀ i, a.index≤i → i<c.index+1 → ¬Optimal k (summary w i) := by
      intro i l v
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with e|e
      · rw [e];exact b
      exact prior _ l e
    runOpt (h:=h) a ⟨c.index+1,c.access.inv ⟨fun t => b (enough t),rfl⟩⟩ (push w c.index s)
      (congrArg (push w c.index) good) (.step path) p
termination_by c
decreasing_by exact ⟨fun t => b (enough t),rfl⟩

def optimal (d : Accepted w) (a : Checkpoint w) (hk : 0<k) : OptReply a k :=
  runOpt (h:=finished d hk) a ⟨a.index,haltAt d hk a.index⟩ a.state a.valid
    .idle (fun _ h l => False.elim (Nat.not_lt_of_le h l))

def OptReply.output (r : OptReply A₀ k) := center r.out.state

theorem OptReply.stable (r : OptReply A₀ k) (hk : 0<k) (v : ValidBefore w r.out.index T) :
    Tube k (guess T) r.output := by
  unfold output
  rw [r.out.valid]
  exact midpoint hk (r.out.valid ▸ r.done) _ v

theorem OptReply.limit (r : OptReply A₀ k) (hk : 0<k) (d : Accepted w) :
    Tube k (guess (point d)) r.output :=
  r.stable hk (before (sound d) _)


theorem OptReply.earliest (r : OptReply A₀ k) (hk : 0<k) (v : ValidBefore w n T)
    (g : A₀.index ≤ n) (s : Safe w n k z) : r.out.index ≤ n :=
  Nat.le_of_not_lt (fun t => r.first _ g t ((minimax hk v).mp ⟨_,s⟩))

theorem OptReply.never_later (r : OptReply A₀ k) (q : Reply A₀ k) :
    r.out.index ≤ q.out.index :=
  Nat.le_of_not_lt (fun t => r.first _ q.trace.monotone t
    (enough (q.out.valid ▸ q.done)))

-- Width exactly 2/4 on the first row cannot certify radius 1/4.
-- Width exactly 1/4 on the second row works for the new rule only.
def stairs : Wire where
  a _ := zero
  b n := match n with
    | 0 => ⟨1,2,by decide⟩
    | 1 => ⟨1,4,by decide⟩
    | _ => zero
  l _ := true
  r _ := true

theorem staircase : Gives stairs (rat zero) := by
  intro p
  constructor
  · exact ⟨fun g => ⟨0,g,rfl⟩,fun ⟨_,g,_⟩ => g⟩
  refine ⟨fun g => ⟨2,g,rfl⟩,?_⟩
  rintro ⟨n,g,_⟩
  have e : le zero (stairs.b n) := by
    cases n with
    | zero => unfold le;decide
    | succ n =>
      cases n with
      | zero => unfold le;decide
      | succ _ => exact refl _
  exact TubePatch.larger e g

#eval let d := intrinsic.mpr (show ∃ T,Gives stairs T from ⟨_,staircase⟩)
      let r := optimal d (start stairs) (k:=4) (by decide)
      let q := resume d (start stairs) (k:=4) (by decide)
      (r.out.index,q.out.index,r.output.v,r.output.d)

#print axioms testOptimal
#print axioms enough
#print axioms runOpt
#print axioms optimal
#print axioms OptReply.stable
#print axioms OptReply.limit
#print axioms OptReply.earliest
#print axioms OptReply.never_later
#print axioms staircase
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
