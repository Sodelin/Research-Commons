import SpikeMatrix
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

variable {b : Nat → Nat → Bool}

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | i+2 => half i + 1

theorem half_odd (n : Nat) : half (n+n+1)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change half (n+n+1+2)=n+1
    rw [half,ih]

def isEven : Nat → Bool
  | 0 => true
  | 1 => false
  | i+2 => isEven i

theorem mark (n : Nat) : isEven (n+n)=true ∧ isEven (n+n+1)=false := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih

theorem different {i j : Nat} (e : i+i+1=j+j) : False := by
  have u := (mark i).2
  rw [e,(mark j).1] at u
  contradiction

theorem cancel {i j : Nat} (e : i+i=j+j) : i=j := by
  have u := half_odd i
  rw [e,half_odd] at u
  exact u.symm

-- Rows at 2n and 2n+1 can carry the same entry. Only a false
-- matrix entry supplies the narrow right report associated to its column.
def source (b : Nat → Nat → Bool) : Wire where
  a _ := zero
  b i := RateMarkov.unit ((walk (half i)).2+1)
  l _ := true
  r i := !(b (walk (half i)).1 (walk (half i)).2)

theorem sound_zero (b : Nat → Nat → Bool) : Sound (source b) (rat zero) :=
  ⟨fun _ _ => noLt (refl _),fun _ _ => noLt (weak (zero_lt _))⟩

theorem blank_iff (b : Nat → Nat → Bool) (i : Nat) :
    ¬supplied (source b) i ↔ b (walk i).1 (walk i).2=true := by
  dsimp only [supplied,source]
  rw [half_odd]
  cases e : b (walk i).1 (walk i).2 with
  | false =>
    exact ⟨fun h => False.elim (h ⟨rfl,rfl,narrow _⟩),fun h => nomatch h⟩
  | true =>
    exact ⟨fun _ => rfl,fun _ h => nomatch h.2.1⟩

theorem rows_iff : Covers (relay2.addr (source b)) ↔ Rows b := by
  constructor
  · intro c a
    obtain ⟨m,e⟩ := c (a+a)
    obtain ⟨i,z|z⟩ := parity m
    · rw [z,even2] at e
      exact False.elim (different e)
    rw [z,odd2] at e
    split at e
    · exact False.elim (different e)
    next u =>
      rw [←cancel e]
      exact ⟨_,(blank_iff b i).mp u⟩
  intro g j
  obtain ⟨a,e|e⟩ := parity j
  · obtain ⟨n,v⟩ := g a
    have h := decoded a n
    have t := (blank_iff b (code a n)).mpr (by rw [h]; exact v)
    refine ⟨code a n+code a n+1,?_⟩
    exact (odd2 (source b) (code a n)).trans (by rw [if_neg t,h,e])
  exact ⟨_,(even2 _ a).trans e.symm⟩

theorem columns (v : Live (sample (source b) path)) : Columns b := by
  intro n
  obtain ⟨i,⟨a,_⟩|⟨z,f⟩⟩ := v _ _ (zero_lt n)
  · exact False.elim (noLt (refl _) a)
  let u := walk (half (path i))
  have s : n<u.2+1 := smaller z
  refine ⟨u.1,u.2,Nat.le_of_lt_succ s,?_⟩
  change (!b u.1 u.2)=true at f
  cases e : b u.1 u.2 with
  | false => rfl
  | true => rw [e] at f;contradiction

theorem necessary (g : Global relay2) : Principle := by
  intro b
  exact (g (source b)).imp rows_iff.mp columns

theorem price_lower (h : Promote) : Principle := necessary (h _ relay2 fair2)

#print axioms half_odd
#print axioms mark
#print axioms different
#print axioms cancel
#print axioms sound_zero
#print axioms blank_iff
#print axioms rows_iff
#print axioms columns
#print axioms necessary
#print axioms price_lower
end Matrix
end SplitCost
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
