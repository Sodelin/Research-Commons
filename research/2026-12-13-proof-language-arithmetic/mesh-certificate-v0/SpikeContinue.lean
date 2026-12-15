import SpikeOptimal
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

variable {v' : Wire}

-- Equality of all four columns, including disabled cells.
def Identical (w v : Wire) (n : Nat) :=
  ∀ i, i<n → w.a i=v.a i ∧ w.b i=v.b i ∧ w.l i=v.l i ∧ w.r i=v.r i

def follow (w : Wire) (n : Nat) (v : Wire) : Wire where
  a i := if i<n then w.a i else v.a (i-n)
  b i := if i<n then w.b i else v.b (i-n)
  l i := if i<n then w.l i else v.l (i-n)
  r i := if i<n then w.r i else v.r (i-n)

theorem agrees (w : Wire) (n : Nat) (v : Wire) : Identical w (follow w n v) n := by
  intro i e
  dsimp only [follow]
  rw [if_pos e,if_pos e,if_pos e,if_pos e]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem offset (n i : Nat) : n+i-n=i := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub];exact ih

theorem continuation (a : ValidBefore w n T) (g : Gives v' T) :
    Gives (follow w n v') T := by
  obtain ⟨l,s⟩ := criterion.mp g
  apply criterion.mpr
  refine ⟨?_,?_,?_⟩
  · intro p q t
    obtain ⟨i,h⟩ := l _ _ t
    refine ⟨n+i,?_⟩
    have e := Nat.not_lt_of_le (Nat.le_add_right n i)
    dsimp only [follow]
    rw [if_neg e,if_neg e,if_neg e,if_neg e,offset]
    exact h
  · intro i
    dsimp only [follow]
    by_cases e : i<n
    · rw [if_pos e,if_pos e];exact a.1 i e
    rw [if_neg e,if_neg e];exact s.1 _
  intro i
  dsimp only [follow]
  by_cases e : i<n
  · rw [if_pos e,if_pos e];exact a.2 i e
  rw [if_neg e,if_neg e];exact s.2 _

def extend (a : ValidBefore w n T) (c : Locator T) :
    {v : Wire // Identical w v n ∧ Accepted v ∧ Gives v T} :=
  let h := continuation a (emitted c)
  ⟨_,agrees _ _ _,intrinsic.mpr ⟨_,h⟩,h⟩

-- A single active tie, with all subsequent reports disabled.
def tie (x : Value) : Wire := ⟨fun _ => x,fun _ => x,fun i => decide (i=0),fun i => decide (i=0)⟩

theorem tie_ok (x : Value) : Gives (tie x) (rat x) :=
  fun _ => ⟨⟨fun h => ⟨0,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩,
    ⟨fun h => ⟨0,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩⟩

theorem tied (a : ValidBefore w n (rat x)) :
    Accepted (follow w n (tie x)) ∧ Gives (follow w n (tie x)) (rat x) := by
  have h := continuation a (tie_ok x)
  exact ⟨intrinsic.mpr ⟨_,h⟩,h⟩

theorem lowerWitness (a : ValidBefore w n T) :
    ∃ x, ValidBefore w n (rat x) ∧ ¬T.U x := by
  have h : ∃ x, (¬T.U x) ∧ ∀ i, i<n → w.l i=true → le (w.a i) x := by
    cases u : (summary w n).lo with
    | none =>
      obtain ⟨x,g⟩ := T.left
      refine ⟨x,T.core.apart _ g,?_⟩
      intro i e l
      obtain ⟨_,b,_⟩ := (extrema w n).1.2 _ e l
      rw [u] at b
      contradiction
    | some x =>
      obtain ⟨i,g,l,rfl⟩ := (extrema w n).1.1 _ u
      refine ⟨_,a.1 i g l,?_⟩
      intro j e t
      obtain ⟨y,b,r⟩ := (extrema w n).1.2 _ e t
      rw [u] at b
      exact (Option.some.inj b).symm ▸ r
  obtain ⟨x,t,g⟩ := h
  exact ⟨x,⟨fun i e l => noLt (g i e l),fun j e r u =>
    a.2 j e r ((T.core.locate (w.b j) x u).resolve_right t)⟩,t⟩

theorem upperWitness (a : ValidBefore w n T) :
    ∃ y, ValidBefore w n (rat y) ∧ ¬T.L y := by
  have h : ∃ y, (¬T.L y) ∧ ∀ j, j<n → w.r j=true → le y (w.b j) := by
    cases u : (summary w n).hi with
    | none =>
      obtain ⟨y,g⟩ := T.right
      refine ⟨y,fun h => T.core.apart _ h g,?_⟩
      intro i e l
      obtain ⟨_,b,_⟩ := (extrema w n).2.2 _ e l
      rw [u] at b
      contradiction
    | some y =>
      obtain ⟨i,g,l,rfl⟩ := (extrema w n).2.1 _ u
      refine ⟨_,a.2 i g l,?_⟩
      intro j e t
      obtain ⟨x,b,r⟩ := (extrema w n).2.2 _ e t
      rw [u] at b
      exact (Option.some.inj b).symm ▸ r
  obtain ⟨y,t,g⟩ := h
  exact ⟨y,⟨fun i e l u => a.1 i e l ((T.core.locate y (w.a i) u).resolve_left t),
    fun j e r => noLt (g j e r)⟩,t⟩

theorem rational_test (hk : 0<k) :
    Safe w n k z ↔ ∀ x, ValidBefore w n (rat x) → Tube k (guess (rat x)) z := by
  refine ⟨fun s x => s (rat x),?_⟩
  intro h T a
  obtain ⟨x,b,l⟩ := lowerWitness a
  obtain ⟨y,c,r⟩ := upperWitness a
  apply (ball hk).mpr
  exact ⟨(T.core.locate _ x ((ball hk).mp (h x b)).1).resolve_right l,
    (T.core.locate y _ ((ball hk).mp (h y c)).2).resolve_left r⟩

#print axioms agrees
#print axioms continuation
#print axioms extend
#print axioms tie_ok
#print axioms tied
#print axioms lowerWitness
#print axioms upperWitness
#print axioms rational_test
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
