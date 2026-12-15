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


-- Return to zero after observing a row whose two active bounds meet.
-- An Accepted input forces weak reverse order to mean equality.
def latch : Query Bool where
  initial := false
  address seen i := if seen then 0 else i
  step _ _ a b l r := (l && r) && decide (b.v*a.d≤a.v*b.d)
  stop _ _ := none

theorem jumped (h : latch.run w (n+1)=true) :
    (record latch w).l n=true ∧ (record latch w).r n=true ∧
    le ((record latch w).b n) ((record latch w).a n) := by
  let t := record latch w
  change ((t.l n && t.r n) && decide ((t.b n).v*(t.a n).d≤(t.a n).v*(t.b n).d))=true at h
  have both : ∀ a b : Bool, (a && b)=true → a=true ∧ b=true := by
    intro a b; cases a <;> cases b <;> intro e <;> first | contradiction | exact ⟨rfl,rfl⟩
  obtain ⟨m,e⟩ := both _ _ h
  obtain ⟨a,b⟩ := both _ _ m
  exact ⟨a,b,of_decide_eq_true e⟩

theorem latch_live (g : Live w) : Live (record latch w) := by
  intro p q pq
  obtain ⟨i,h⟩ := g p q pq
  by_cases z : latch.run w i=true
  · cases i with
    | zero => contradiction
    | succ j =>
      obtain ⟨l,r,b⟩ := jumped z
      let t := record latch w
      refine ⟨j,?_⟩
      by_cases s : p.v*(t.a j).d < (t.a j).v*p.d
      · exact .inl ⟨s,l⟩
      exact .inr ⟨CutAudit.down (L:=(rat q).L) (x:=t.b j) (y:=p) (rat q).core (FamilyFTC.trans b (order s)) pq,r⟩
  have a : latch.addr w i=i := if_neg z
  refine ⟨i,?_⟩
  dsimp only [record,sample]
  rw [a]
  exact h

theorem latch_all : Universal latch := by
  apply cut_iff.mpr
  intro w d
  exact criterion.mpr ⟨latch_live d.live,
    fun i => (sound d).1 (latch.addr w i),fun i => (sound d).2 (latch.addr w i)⟩

theorem repeats (i : Nat) : latch.addr (dormant 0) i=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let w := dormant 0
    change (if ((w.l (latch.addr w i) && w.r (latch.addr w i)) &&
      decide ((w.b (latch.addr w i)).v*(w.a (latch.addr w i)).d≤
        (w.a (latch.addr w i)).v*(w.b (latch.addr w i)).d)) then 0 else i+1)=0
    rw [ih]
    rfl

theorem strict_difference :
    Universal latch ∧ ∃ v : Wire, Accepted v ∧ ¬Covers (latch.addr v) := by
  refine ⟨latch_all,dormant 0,intrinsic.mpr ⟨_,resting 0⟩,?_⟩
  intro h
  obtain ⟨i,h⟩ := h 1
  rw [repeats] at h
  contradiction

#eval let e := intrinsic.mpr (show ∃ T, Gives (dormant 4) T from ⟨_,resting 4⟩)
      let z := (tapeFor latch_all e).val 64
      (latch.addr (dormant 0) 7,latch.addr (dormant 4) 5,z.v,z.d)

#print axioms jumped
#print axioms latch_live
#print axioms latch_all
#print axioms repeats
#print axioms strict_difference

end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
