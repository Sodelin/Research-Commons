import SpikePolicy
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


-- A single sharp row test at k=2*den(p)*den(q) decides which
-- observation separates p<q. No assumption on the remaining wire.
theorem strict_probe (h : lt p q)
    (a : Optimal (2*(p.d*q.d)) (summary w n)) :
    ∃ i, i<n ∧ ((lt p (w.a i) ∧ w.l i=true) ∨ (lt (w.b i) q ∧ w.r i=true)) := by
  have e := mulPos p.pos q.pos
  have g := scale e (show 1≤q.v*p.d-p.v*q.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at g
  have pq : Sep (p.d*q.d) p q := g
  unfold Optimal at a
  split at a
  next x y l r =>
    obtain ⟨i,u,f,rfl⟩ := (extrema w n).1.1 _ l
    obtain ⟨j,v,g,rfl⟩ := (extrema w n).2.1 _ r
    by_cases b : p.v*(w.a i).d < (w.a i).v*p.d
    · exact ⟨i,u,.inl ⟨b,f⟩⟩
    by_cases c : (w.b j).v*q.d < q.v*(w.b j).d
    · exact ⟨j,v,.inr ⟨c,g⟩⟩
    have s := CutMesh.left e (x:=w.a i) (order b) (CutMesh.right e (z:=w.b j) (order c) pq)
    have t := scale (SignedOrderCore.positive 1) s
    rw [←slide _ (p.d*q.d)] at t
    exact False.elim (a t)
  exact False.elim a

def Universal (p : Query S₀) := ∀ k : Int, 0<k →
  ∃ S : Type, ∃ q : Query S, Implements q p.addr ∧ Correct q k ∧ Total q

theorem precise (h : Universal p₀) (d : Accepted w) :
    Gives (record p₀ w) (point d) := by
  apply criterion.mpr
  refine ⟨?_,fun i => (sound d).1 (p₀.addr w i),fun i => (sound d).2 (p₀.addr w i)⟩
  intro p q u
  have k := mulPos (SignedOrderCore.positive 1) (mulPos p.pos q.pos)
  obtain ⟨n,o⟩ := (adaptive_iff k).mp (h _ k) w d
  obtain ⟨i,_,a⟩ := strict_probe u o
  exact ⟨i,a⟩

theorem universal_iff : Universal p₀ ↔ ∀ w : Wire, Accepted w → Accepted (record p₀ w) := by
  constructor
  · exact fun h _ d => intrinsic.mpr ⟨_,precise h d⟩
  intro a k hk
  apply (adaptive_iff hk).mpr
  intro w d
  obtain ⟨n,o⟩ := finished (a w d) hk
  exact ⟨n,enough o⟩

theorem cut_iff : Universal p₀ ↔ ∀ w : Wire, ∀ d : Accepted w, Gives (record p₀ w) (point d) :=
  ⟨fun h _ d => precise h d,
    fun h => universal_iff.mpr (fun w d => intrinsic.mpr ⟨_,h w d⟩)⟩

-- Each requested n runs its own adaptive watch from scratch.
def tapeFor (h : Universal p₀) (d : Accepted w) : {s : Nat → Value // Tape (point d) s} :=
  let k := fun n => mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n)
  let g := fun n => (adaptive_iff (k n)).mp (h _ (k n))
  ⟨fun n => (answerFor (g n) d).value, fun n => valid (k n) (g n) d⟩

#print axioms strict_probe
#print axioms precise
#print axioms universal_iff
#print axioms cut_iff
#print axioms tapeFor

end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
