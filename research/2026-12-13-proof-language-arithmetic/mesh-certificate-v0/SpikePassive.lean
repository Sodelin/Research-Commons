import SpikeWire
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

def Gives (w : Wire) (T : Point) := ∀ p, (T.L p ↔ w.Left p) ∧ (T.U p ↔ w.Right p)

theorem criterion : Gives w T ↔ Live w ∧ Sound w T := by
  refine ⟨fun d => ⟨?_,?_,?_⟩,fun ⟨v,h⟩ => tests v h⟩
  · intro p q h
    rcases T.core.locate _ _ h with a|b
    · obtain ⟨i,l⟩ := (d p).1.mp a
      exact ⟨i,.inl l⟩
    obtain ⟨i,l⟩ := (d q).2.mp b
    exact ⟨i,.inr l⟩
  · intro n l t
    obtain ⟨q,g,r⟩ := T.core.right _ t
    exact T.core.apart _ ((d q).1.mpr ⟨n,g,l⟩) r
  intro n r t
  obtain ⟨q,g,l⟩ := T.core.left _ t
  exact T.core.apart _ l ((d q).2.mpr ⟨n,g,r⟩)

theorem intrinsic : Accepted w ↔ ∃ T, Gives w T :=
  ⟨fun d => ⟨_,tests d.live (sound d)⟩,
   fun ⟨_,d⟩ => accepted (criterion.mp d).1 (criterion.mp d).2⟩

def fixedFrames (c : Locator T) (n : Nat) : Frame T (stage n) :=
  bracket c (enclose c).left (enclose c).right (SignedOrderCore.positive n)

def emit (c : Locator T) : Wire where
  a n := (fixedFrames c n).low
  b n := (fixedFrames c n).high
  l _ := true
  r _ := true

theorem emitted (c : Locator T) : Gives (emit c) T := by
  apply criterion.mpr
  refine ⟨?_,fun n _ => T.core.apart _ (fixedFrames c n).left,
    fun n _ v => T.core.apart _ v (fixedFrames c n).right⟩
  intro p q h
  have e := mulPos p.pos q.pos
  obtain ⟨n,g⟩ := oneRep e
  change p.d*q.d=stage n at g
  have sep : Sep (stage n) p q := by
    rw [←g]
    have v := scale e (show 1≤q.v*p.d-p.v*q.d from (gap _ _).mp h)
    rw [timesComm _ 1,Int.one_mul] at v
    exact v
  let f := fixedFrames c n
  refine ⟨n,?_⟩
  by_cases a : p.v*f.low.d < f.low.v*p.d
  · exact .inl ⟨a,rfl⟩
  by_cases b : f.high.v*q.d < q.v*f.high.d
  · exact .inr ⟨b,rfl⟩
  have k := SignedOrderCore.positive n
  exact False.elim (f.narrow (CutMesh.left k (order a) (CutMesh.right k (order b) sep)))

def passive (d : Pulse T) : {w : Wire // Gives w T} :=
  ⟨_,emitted (sharpen d)⟩

def active (g : Gives w T) : Pulse T :=
  (enumerate (automatic_spec (get (criterion.mp g).1 (criterion.mp g).2))).shrink

theorem cost : (∀ w : Wire, ∀ d : Accepted w, (point d).L lo → (point d).U hi →
    ∃ Z, FromLeft step lo hi (point d) Z) ↔ DataLPO := by
  apply Iff.trans _ pulse_cost
  refine ⟨?_,fun h _ d l r => h _ l r (active (tests d.live (sound d)))⟩
  intro h T l r t
  let g := passive t
  have a := intrinsic.mpr (show ∃ X, Gives g.val X from ⟨_,g.property⟩)
  have k := (price ((g.property lo).1.mp l) ((g.property hi).2.mp r)).mp
    (h g.val a ((g.property lo).1.mp l) ((g.property hi).2.mp r))
  exact (price l r).mpr (k.imp (g.property zero).1.mpr (fun y x => y ((g.property zero).1.mp x)))

-- Two disjoint active indices, both reporting the exact endpoint.
-- Dummy inactive entries need not even be in the right order.
def sparse : Wire where
  a n := if n=7 then zero else hi
  b n := if n=55 then zero else lo
  l n := decide (n=7)
  r n := decide (n=55)

theorem sparse_ok : Gives sparse (rat zero) := by
  intro p
  constructor
  · refine ⟨fun e => ⟨7,e,rfl⟩,?_⟩
    rintro ⟨n,a,l⟩
    have u : n=7 := of_decide_eq_true l
    subst n
    exact a
  refine ⟨fun e => ⟨55,e,rfl⟩,?_⟩
  rintro ⟨n,b,r⟩
  have u : n=55 := of_decide_eq_true r
  subst n
  exact b

#eval let d := intrinsic.mpr (show ∃ T, Gives sparse T from ⟨_,sparse_ok⟩); let x := (read d).val 3; (x.v,x.d)
#print axioms sparse_ok
#print axioms criterion
#print axioms intrinsic
#print axioms emit
#print axioms emitted
#print axioms passive
#print axioms active
#print axioms cost
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
