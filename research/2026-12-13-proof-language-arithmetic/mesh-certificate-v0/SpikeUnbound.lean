import SpikeExtract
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

-- Both initially unknown bounds are recovered from the locator.
-- The point's two inhabitedness proofs are only used to prove stopping.
structure Box (T : Point) where
  lo : Value
  hi : Value
  left : T.L lo
  right : T.U hi

private theorem integerLT (h : i<j) : lt (atom i) (atom j) := by
  change i*1 < j*1
  rw [timesComm i, timesComm j,Int.one_mul,Int.one_mul]
  exact h

private theorem leftProbe (n : Nat) :
    lt (atom (-(stage n+1))) (atom (-stage n)) := by
  apply integerLT
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact (gap _ _).mp (show stage n<stage n+1 from refl _)

def tryBox (c : Locator T) (n : Nat) : Option (Box T) :=
  match c _ _ (leftProbe n), c _ _ (integerLT (show stage n<stage n+1 from refl _)) with
  | .inl l, .inr r => some ⟨_,_,l,r⟩
  | _, _ => none

theorem outer (T : Point) : ∃ n, T.L (atom (-stage n)) ∧ T.U (atom (stage n)) := by
  obtain ⟨x,h⟩ := T.left
  obtain ⟨y,g⟩ := T.right
  have pick (i j : Int) : ∃ m, i≤m ∧ j≤m := by
    by_cases a : i<j
    · exact ⟨j,weak a,refl _⟩
    exact ⟨i,refl _,order a⟩
  obtain ⟨m,l,r⟩ := pick (-x.v) y.v
  obtain ⟨u,e,f⟩ := pick 1 m
  have pos : 0<u := e
  obtain ⟨n,un⟩ := oneRep pos
  have d (z : Value) : u ≤ u*z.d := by
    have a := scale pos (show 1≤z.d from z.pos)
    rw [timesComm _ 1,Int.one_mul] at a
    exact a
  have low := negOrder (tri (tri l f) (d x))
  rw [Int.neg_neg,timesComm u,←timesNeg,timesComm] at low
  have high := tri (tri r f) (d y)
  change u=stage n at un
  refine ⟨n,?_,?_⟩
  · rw [←un]
    apply CutAudit.down T.core _ h
    change -u*x.d ≤ x.v*1
    rw [timesComm x.v,Int.one_mul]
    exact low
  · rw [←un]
    apply CutAudit.up T.core _ g
    change y.v*1 ≤ u*y.d
    rw [timesComm y.v,Int.one_mul]
    exact high

theorem halts (c : Locator T) : ∃ n, (tryBox c n).isSome=true := by
  obtain ⟨n,l,r⟩ := outer T
  refine ⟨n,?_⟩
  unfold tryBox
  cases c _ _ (leftProbe n) with
  | inr a => exact False.elim (T.core.apart _ l a)
  | inl a =>
    cases c _ _ (integerLT (show stage n<stage n+1 from refl _)) with
    | inl b => exact False.elim (T.core.apart _ b r)
    | inr b => rfl

def enclose (c : Locator T) : Box T :=
  let n := locate (P:=fun n => (tryBox c n).isSome=true) (fun _ => inferInstance) (halts c)
  (tryBox c n.val).get n.property

def automatic (c : Locator T) : Nat → Value :=
  let b := enclose c
  extract c b.left b.right

theorem automatic_spec (c : Locator T) : Tape T (automatic c) :=
  exact_tape c (enclose c).left (enclose c).right

def fromTests (d : Tests T) : {s : Nat → Value // Tape T s} :=
  ⟨automatic (probe d),automatic_spec (probe d)⟩

-- Only the exact stage 'delay' reports successful comparisons.
-- Nonmonotone streams are allowed, with no response deadline required.
def delayed (x : Value) (delay : Nat) : Tests (rat x) where
  left p n := if n=delay then decide (p.v*x.d<x.v*p.d) else false
  right q n := if n=delay then decide (x.v*q.d<q.v*x.d) else false
  lower p := by
    refine ⟨fun h => ⟨delay,by rw [if_pos rfl];exact decide_eq_true h⟩,?_⟩
    rintro ⟨n,h⟩
    split at h
    · exact @of_decide_eq_true (p.v*x.d<x.v*p.d) _ h
    contradiction
  upper q := by
    refine ⟨fun h => ⟨delay,by rw [if_pos rfl];exact decide_eq_true h⟩,?_⟩
    rintro ⟨n,h⟩
    split at h
    · exact @of_decide_eq_true (x.v*q.d<q.v*x.d) _ h
    contradiction

#eval let b := enclose (probe (delayed (atom (-10)) 7)); (b.lo.v,b.hi.v)
#eval let v := (fromTests (delayed (atom (-10)) 7)).val 3; (v.v,v.d)
#print axioms delayed
#eval let b := enclose (probe origin); (b.lo.v,b.hi.v)
#eval let v := (fromTests origin).val 3; (v.v,v.d)
#print axioms tryBox
#print axioms outer
#print axioms halts
#print axioms enclose
#print axioms automatic
#print axioms automatic_spec
#print axioms fromTests
end Binary
end Stair
end Twin
end Spike.Stack
