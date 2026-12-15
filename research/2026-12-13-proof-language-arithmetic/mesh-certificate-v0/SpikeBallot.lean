import SpikeRows
import SpikeBeacon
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


namespace Challenge
variable {j₀ : Nat}

namespace SplitCost

namespace Matrix

-- Enumerate every pair of raw rational encodings, not just reduced forms.
def integer (i : Nat) : Int :=
  if (walk i).1=0 then Int.ofNat (walk i).2 else Int.negSucc (walk i).2

theorem integers (v : Int) : ∃ i, integer i=v := by
  cases v with
  | ofNat n => exact ⟨code 0 n,by unfold integer;rw [decoded];rfl⟩
  | negSucc n => exact ⟨code 1 n,by unfold integer;rw [decoded];rfl⟩

def frac (i : Nat) : Value :=
  ⟨integer (walk i).1,Int.ofNat ((walk i).2+1),SignedOrderCore.positive _⟩

theorem fractions (x : Value) : ∃ i, frac i=x := by
  obtain ⟨v,d,h⟩ := x
  obtain ⟨a,e⟩ := integers v
  obtain ⟨b,rfl⟩ := oneRep h
  refine ⟨code a b,?_⟩
  subst v
  exact congrArg (fun u : Nat × Nat => (⟨integer u.1,Int.ofNat (u.2+1),
    SignedOrderCore.positive _⟩ : Value)) (decoded a b)

def leftCode (n : Nat) := frac (walk n).1
def rightCode (n : Nat) := frac (walk n).2

theorem pairs (p q : Value) : ∃ n, leftCode n=p ∧ rightCode n=q := by
  obtain ⟨a,rfl⟩ := fractions p
  obtain ⟨b,rfl⟩ := fractions q
  refine ⟨code a b,?_⟩
  unfold leftCode rightCode
  rw [decoded]
  exact ⟨rfl,rfl⟩

-- Decidable unbounded search on one query pair. Its termination proof
-- is exactly the individual Fair obligation, not the desired global split.
def vote (f : Fair p₀) (w : Wire) (a : Nat) (p q : Value) :
    {v : Bool // (v=true → Visits p₀ w a) ∧
      (v=false → lt p q → ∃ i, Separates (record p₀ w) p q i)} :=
  if h : p.v*q.d < q.v*p.d then
    let i := locate (checkEvent p₀ w a p q) (f w a p q h)
    if e : p₀.addr w i.val=a then
      ⟨true,fun _ => ⟨_,e⟩,fun t => nomatch t⟩
    else ⟨false,(fun t => nomatch t),fun _ _ => ⟨_,i.property.resolve_left e⟩⟩
  else ⟨false,(fun t => nomatch t),fun _ t => False.elim (h t)⟩

def Test (r : Query S₀) (w : Wire) (n : Nat) :=
  lt (leftCode n) (rightCode n) →
    ∃ i, Separates (record r w) (leftCode n) (rightCode n) i

-- Column j includes all j+1 comparisons through j. One false entry
-- far enough along therefore solves any prescribed comparison.
def ballot (f : Fair p₀) (w : Wire) (a : Nat) (j : Nat) :
    {v : Bool // (v=true → Visits p₀ w a) ∧ (v=false → ∀ n, n≤j → Test p₀ w n)} :=
  match j with
  | 0 =>
    let z := vote f w a (leftCode 0) (rightCode 0)
    ⟨z.val,z.property.1,fun e n u => (Nat.eq_zero_of_le_zero u).symm ▸ z.property.2 e⟩
  | i+1 =>
    let z := vote f w a (leftCode (i+1)) (rightCode (i+1))
    let r := ballot f w a i
    if b : z.val=true then
      ⟨true,fun _ => z.property.1 b,fun e => nomatch e⟩
    else ⟨r.val,r.property.1,by
      intro e n u
      rcases Nat.eq_or_lt_of_le u with s|s
      · rw [s]
        exact z.property.2 (Bool.eq_false_iff.mpr b)
      exact r.property.2 e n (Nat.le_of_lt_succ s)⟩

theorem promote (m : Principle) : Promote := by
  intro S r f w
  rcases m (fun i j => (ballot f w i j).val) with h|h
  · left
    intro i
    obtain ⟨j,u⟩ := h i
    exact (ballot f w i j).property.1 u
  right
  intro p q u
  obtain ⟨n,rfl,rfl⟩ := pairs p q
  obtain ⟨i,j,t,b⟩ := h n
  exact (ballot f w i j).property.2 b n t u

theorem global_iff : Promote ↔ Principle := ⟨price_lower,promote⟩

theorem single_iff : Global relay2 ↔ Principle :=
  ⟨necessary,fun m => promote m _ relay2 fair2⟩

#print axioms integers
#print axioms fractions
#print axioms pairs
#print axioms vote
#print axioms ballot
#print axioms promote
#print axioms global_iff
#print axioms single_iff
end Matrix
end SplitCost
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
