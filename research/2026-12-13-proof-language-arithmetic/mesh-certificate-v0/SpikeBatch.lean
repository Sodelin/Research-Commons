import SpikeSession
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


namespace Session

variable {a₀ a₁ : Park p₀ w}

theorem persistsAt {m : Nat} (hk : 0<k) (h : Optimal k (summary w n)) (u : n≤m)
    (v : ValidBefore w m T) : Optimal k (summary w m) := by
  apply (minimax hk v).mp
  refine ⟨_,fun X g => midpoint hk h X ?_⟩
  exact ⟨fun i e => g.1 i (Nat.lt_of_lt_of_le e u),
         fun i e => g.2 i (Nat.lt_of_lt_of_le e u)⟩

theorem Served.through (r : Served a₀ k) (hk : 0<k) (d : Accepted (record p₀ w)) (n : Nat) :
    r.out.index≤n ↔ a₀.index≤n ∧ Optimal k (summary (record p₀ w) n) :=
  ⟨fun h => ⟨Nat.le_trans r.trace.le h,persistsAt hk r.met h (before (sound d) _)⟩,
    fun ⟨m,v⟩ => Nat.le_of_not_lt (fun t => r.first n m t v)⟩

theorem Served.earliest (r : Served a₀ k) (hk : 0<k) (d : Accepted w)
    (m : Implements p₁ p₀.addr) (c : Correct p₁ k) (t : First p₁ w n z)
    (h : a₀.index≤n) : r.out.index≤n :=
  Nat.le_of_not_lt (fun u => r.first _ h u (necessary_at hk m c d t))

-- Request j asks for strict radius 1/(j+1). No answers are buffered.
def serve (d : Accepted (record p₀ w)) (a : Park p₀ w) : List Nat → Park p₀ w
  | [] => a
  | j::js => serve d (request d a (SignedOrderCore.positive j)).out js

theorem route (d : Accepted (record p₀ w)) (a : Park p₀ w) (js : List Nat) :
    Route a (serve d a js) := by
  induction js generalizing a with
  | nil => exact .stay
  | cons j js ih =>
    exact (request d a (SignedOrderCore.positive j)).trace.join (ih _)

theorem complete (d : Accepted (record p₀ w)) (a : Park p₀ w) (js : List Nat) (n : Nat) :
    (serve d a js).index≤n ↔
    a.index≤n ∧ ∀ j, j ∈ js → Optimal (stage j) (summary (record p₀ w) n) := by
  induction js generalizing a with
  | nil =>
    exact ⟨fun e => ⟨e,fun j m => nomatch m⟩,fun h => h.1⟩
  | cons j js ih =>
    let r := request d a (SignedOrderCore.positive j)
    have t := r.through (SignedOrderCore.positive j) d n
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

theorem sameCursor (d : Accepted (record p₀ w)) (a : Park p₀ w) {js ks : List Nat}
    (m : ∀ i, i ∈ js ↔ i ∈ ks) :
    (serve d a js).index=(serve d a ks).index := by
  apply Nat.le_antisymm
  · obtain ⟨h,b⟩ := (complete d a ks _).mp (Nat.le_refl _)
    exact (complete d a js _).mpr ⟨h,fun i v => b i ((m i).mp v)⟩
  obtain ⟨h,b⟩ := (complete d a js _).mp (Nat.le_refl _)
  exact (complete d a ks _).mpr ⟨h,fun i v => b i ((m i).mpr v)⟩


-- Includes the original policy's state, even if it has no equality test.
theorem samePark (h : a₀.index=a₁.index) : a₀=a₁ := by
  cases a₀ with
  | mk i x g =>
    cases a₁ with
    | mk j y t =>
      change i=j at h
      subst j
      subst x
      subst y
      rfl

theorem sameRun (d : Accepted (record p₀ w)) (a : Park p₀ w) {js ks : List Nat}
    (m : ∀ i, i ∈ js ↔ i ∈ ks) :
    serve d a js=serve d a ks :=
  samePark (sameCursor d a m)

theorem coversAll (d : Accepted (record p₀ w)) (a : Park p₀ w) (js : List Nat)
    (b : Accepted w) (j : Nat) (m : j ∈ js) :
    Tube (stage j) (guess (point b)) (center (serve d a js).state.2) := by
  rw [(serve d a js).valid]
  exact midpoint (SignedOrderCore.positive j) (((complete d a js _).mp (Nat.le_refl _)).2 j m)
    _ (before ⟨fun i => (sound b).1 (p₀.addr w i), fun i => (sound b).2 (p₀.addr w i)⟩ _)

#eval let d := intrinsic.mpr (show ∃ T,Gives stairs T from ⟨_,staircase⟩)
      let g := (universal_iff.mp latch_all) stairs d
      let a := serve g (init latch stairs) [3]
      let b := serve g a [0,3]
      let c := serve g b [7,1]
      let e := serve g (init latch stairs) [7,3,1,0]
      (a.index,b.index,c.index,e.index,address c)
#print axioms persistsAt
#print axioms Served.through
#print axioms Served.earliest
#print axioms serve
#print axioms route
#print axioms complete
#print axioms sameCursor
#print axioms samePark
#print axioms sameRun
#print axioms coversAll
end Session
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
