import SpikeResume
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

theorem Reply.through (r : Reply A₀ k) (hk : 0<k) (n : Nat) :
    r.out.index≤n ↔ A₀.index≤n ∧ Narrow k (summary w n) :=
  ⟨fun h => ⟨Nat.le_trans r.trace.monotone h,persists hk (r.out.valid ▸ r.done) h⟩,
    fun ⟨m,v⟩ => Nat.le_of_not_lt (fun t => r.first n m t v)⟩

-- Request j means strict width below 1/(j+1). No answers are buffered.
def serve (d : Accepted w) (a : Checkpoint w) : List Nat → Checkpoint w
  | [] => a
  | j::js => serve d (resume d a (SignedOrderCore.positive j)).out js

theorem route (d : Accepted w) (a : Checkpoint w) (js : List Nat) :
    Trace a (serve d a js) := by
  induction js generalizing a with
  | nil => exact .idle
  | cons j js ih =>
    exact (resume d a (SignedOrderCore.positive j)).trace.follow (ih _)

theorem complete (d : Accepted w) (a : Checkpoint w) (js : List Nat) (n : Nat) :
    (serve d a js).index≤n ↔
    a.index≤n ∧ ∀ j, j ∈ js → Narrow (stage j) (summary w n) := by
  induction js generalizing a with
  | nil =>
    exact ⟨fun e => ⟨e,fun j m => nomatch m⟩,fun h => h.1⟩
  | cons j js ih =>
    let r := resume d a (SignedOrderCore.positive j)
    have t := r.through (SignedOrderCore.positive j) n
    refine (ih r.out).trans ?_
    constructor
    · rintro ⟨g,b⟩
      refine ⟨(t.mp g).1,?_⟩
      intro i c
      cases c with
      | head => exact (t.mp g).2
      | tail _ u => exact b _ u
    rintro ⟨e,g⟩
    exact ⟨t.mpr ⟨e,g _ (.head _)⟩,fun i m => g _ (.tail _ m)⟩

theorem sameCursor (d : Accepted w) (a : Checkpoint w) {js ks : List Nat}
    (m : ∀ i, i ∈ js ↔ i ∈ ks) :
    (serve d a js).index=(serve d a ks).index := by
  apply Nat.le_antisymm
  · obtain ⟨h,b⟩ := (complete d a ks _).mp (Nat.le_refl _)
    exact (complete d a js _).mpr ⟨h,fun i v => b i ((m i).mp v)⟩
  obtain ⟨h,b⟩ := (complete d a js _).mp (Nat.le_refl _)
  exact (complete d a ks _).mpr ⟨h,fun i v => b i ((m i).mpr v)⟩

theorem serve_precise (d : Accepted w) (a : Checkpoint w) (js : List Nat)
    (h : ValidBefore w (serve d a js).index T) (j : Nat) (m : j ∈ js) :
    Tube (stage j) (guess T) (answer (serve d a js).state) := by
  rw [(serve d a js).valid]
  exact stable (SignedOrderCore.positive j) (((complete d a js _).mp (Nat.le_refl _)).2 j m) h

#eval let g := passive intermittent; let d := intrinsic.mpr (show ∃ T, Gives g.val T from ⟨_,g.property⟩)
      let a := serve d (start g.val) [2]
      let b := serve d a [0,2]
      let c := serve d b [8,3]
      let e := serve d (start g.val) [8,3,0,2]
      (a.index,b.index,c.index,e.index)
#print axioms Reply.through
#print axioms serve
#print axioms route
#print axioms complete
#print axioms sameCursor
#print axioms serve_precise
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
