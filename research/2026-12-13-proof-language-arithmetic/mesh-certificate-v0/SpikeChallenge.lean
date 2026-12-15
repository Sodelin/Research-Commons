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


namespace Challenge
variable {j₀ : Nat}

-- Replace an entire row iff it is at the challenged address or
-- contradicts the proposed rational. Inactive data still matter to a
-- policy: when no replacement is made those data are copied literally.
def Conflict (w : Wire) (x : Value) (i : Nat) :=
  (w.l i=true ∧ lt x (w.a i)) ∨ (w.r i=true ∧ lt (w.b i) x)

instance trial (w : Wire) (x : Value) (i : Nat) : Decidable (Conflict w x i) := by
  unfold Conflict lt; exact inferInstance

def swap (w : Wire) (x : Value) (j i : Nat) := i=j ∨ Conflict w x i

instance swapTest (w : Wire) (x : Value) (j i : Nat) : Decidable (swap w x j i) := by
  unfold swap; exact inferInstance

def sanitize (w : Wire) (x : Value) (j : Nat) : Wire where
  a i := if swap w x j i then x else w.a i
  b i := if swap w x j i then x else w.b i
  l i := if swap w x j i then true else w.l i
  r i := if swap w x j i then true else w.r i

theorem clean (w : Wire) (x : Value) (j : Nat) :
    Gives (sanitize w x j) (rat x) := by
  apply criterion.mpr
  constructor
  · intro p q h
    refine ⟨j,?_⟩
    have t : swap w x j j := .inl rfl
    dsimp only [sanitize]
    rw [if_pos t,if_pos t,if_pos t,if_pos t]
    exact ((rat x).core.locate _ _ h).imp (fun e => ⟨e,rfl⟩) (fun e => ⟨e,rfl⟩)
  constructor
  · intro i
    dsimp only [sanitize]
    by_cases t : swap w x j i
    · rw [if_pos t,if_pos t]
      exact fun _ => noLt (refl _)
    rw [if_neg t,if_neg t]
    exact fun l h => t (.inr (.inl ⟨l,h⟩))
  intro i
  dsimp only [sanitize]
  by_cases t : swap w x j i
  · rw [if_pos t,if_pos t]
    exact fun _ => noLt (refl _)
  rw [if_neg t,if_neg t]
  exact fun r h => t (.inr (.inr ⟨r,h⟩))

theorem untouched (g : ∀ i, i<n → ¬ swap w x j₀ (path i)) :
    Identical (sample w path) (sample (sanitize w x j₀) path) n := by
  intro i h
  dsimp only [sample,sanitize]
  rw [if_neg (g i h),if_neg (g i h),if_neg (g i h),if_neg (g i h)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem mirror (p : Query S₀) (k : Int)
    (h : Identical (record p w) (sample v' (p.addr w)) n) :
    (watch p k).run w n=(watch p k).run v' n := by
  apply indistinguishable
  intro i u
  have e : (watch p k).addr w i=p.addr w i := by
    unfold addr; rw [coupled]; rfl
  dsimp only [sample]
  rw [e]
  exact h i u

theorem retain (h : Identical (record p₀ w) (sample v' (p₀.addr w)) n)
    (f : First (watch p₀ k) v' n z) : First (watch p₀ k) w n z := by
  constructor
  · rw [mirror _ _ h]
    exact f.1
  intro i u
  rw [mirror _ _ (h.restrict (Nat.le_of_lt u))]
  exact f.2 i u

theorem decisive (g : First (watch p₀ k) w n z) :
    Optimal k (summary (record p₀ w) n) := by
  have h := g.1
  rw [decision] at h
  split at h
  · assumption
  contradiction

theorem finite (p : Query S₀) (w : Wire) (x : Value) (j n : Nat) :
    (∃ i, i<n ∧ swap w x j (p.addr w i)) ∨
    ∀ i, i<n → ¬swap w x j (p.addr w i) := by
  induction n with
  | zero => exact .inr (fun i h => False.elim (Nat.not_lt_zero _ h))
  | succ i ih =>
    by_cases e : swap w x j (p.addr w i)
    · exact .inl ⟨i,Nat.lt_succ_self _,e⟩
    rcases ih with ⟨r,h,u⟩|g
    · exact .inl ⟨r,Nat.lt_succ_of_lt h,u⟩
    right
    intro r h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with a|a
    · exact a.symm ▸ e
    exact g r a

-- No validity, consistency, or termination assumption on w.
theorem either_hit (g : First (watch p₀ k) (sanitize w x j₀) n z) :
    (∃ i, i<n ∧ p₀.addr w i=j₀) ∨
    (∃ i, i<n ∧ Conflict (record p₀ w) x i) ∨
    First (watch p₀ k) w n z := by
  rcases finite p₀ w x j₀ n with ⟨i,h,e|e⟩|a
  · exact .inl ⟨i,h,e⟩
  · exact .inr (.inl ⟨i,h,e⟩)
  exact .inr (.inr (retain (untouched a) g))

#print axioms clean
#print axioms untouched
#print axioms mirror
#print axioms retain
#print axioms decisive
#print axioms finite
#print axioms either_hit
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
