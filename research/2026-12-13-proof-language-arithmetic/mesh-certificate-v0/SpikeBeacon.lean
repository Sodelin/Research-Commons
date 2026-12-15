import SpikeFair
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

-- Isolated exact beacon at j. All other active lower reports are ≤p,
-- all other active upper reports are ≥q. Inactive payloads unrestricted.
def Isolated (w : Wire) (j : Nat) (p q : Value) :=
  w.a j=p ∧ w.b j=p ∧ w.l j=true ∧ w.r j=true ∧
    ∀ i, i≠j → ¬Separates w p q i

def Finds (r : Query S₀) :=
  ∀ w : Wire, ∀ j : Nat, ∀ p q : Value, lt p q → Isolated w j p q →
    ∃ i, r.addr w i=j

-- Even this narrow testing class consists of genuine accepted inputs.
theorem genuine (h : lt p q) (s : Isolated w j₀ p q) : Gives w (rat p) := by
  obtain ⟨a,b,l,r,v⟩ := s
  apply criterion.mpr
  constructor
  · intro x y t
    refine ⟨j₀,?_⟩
    rw [a,b]
    exact ((rat p).core.locate _ _ t).imp (fun e => ⟨e,l⟩) (fun e => ⟨e,r⟩)
  constructor
  · intro i f u
    by_cases e : i=j₀
    · rw [e,a] at u
      exact noLt (refl _) u
    exact v i e (.inl ⟨u,f⟩)
  intro i f u
  by_cases e : i=j₀
  · rw [e,b] at u
    exact noLt (refl _) u
  exact v i e (.inr ⟨CutAudit.up (U:=(rat (w.b i)).U) (rat (w.b i)).core (weak h) u,f⟩)

-- Test only upper answers on isolated inputs. No lower answer is asked.
def UpperOnly (r : Query S₀) :=
  ∀ w : Wire, ∀ j : Nat, ∀ p q : Value, lt p q → Isolated w j p q →
    Right (record r w) q

theorem upper_test (u : Universal p₀) : UpperOnly p₀ := by
  intro w j p q h s
  have g := genuine h s
  have d := intrinsic.mpr (show ∃ T, Gives w T from ⟨_,g⟩)
  exact (precise u d q).2.mp ((g q).2.mp h)

theorem forced (u : UpperOnly p₀) : Finds p₀ := by
  intro w j p q h s
  obtain ⟨i,t,f⟩ := u w j p q h s
  refine ⟨i,?_⟩
  by_cases e : p₀.addr w i=j
  · exact e
  exact False.elim (s.2.2.2.2 _ e (.inr ⟨t,f⟩))

instance separation (w : Wire) (p q : Value) (i : Nat) : Decidable (Separates w p q i) := by
  unfold Separates lt; exact inferInstance

-- Keep the full row when no event occurs; otherwise disable reports
-- except at the target, where both reports are exactly p.
def beacon (w : Wire) (j : Nat) (p q : Value) : Wire where
  a i := if i=j then p else w.a i
  b i := if i=j then p else w.b i
  l i := if i=j then true else if Separates w p q i then false else w.l i
  r i := if i=j then true else if Separates w p q i then false else w.r i

theorem isolated (w : Wire) (j : Nat) (p q : Value) :
    Isolated (beacon w j p q) j p q := by
  unfold Isolated
  dsimp only [beacon]
  rw [if_pos rfl,if_pos rfl,if_pos rfl,if_pos rfl]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i e
  unfold Separates
  dsimp only [beacon]
  rw [if_neg e,if_neg e,if_neg e,if_neg e]
  split
  · rintro (⟨_,t⟩|⟨_,t⟩) <;> contradiction
  assumption

instance checkEvent (r : Query S₀) (w : Wire) (j : Nat) (p q : Value) (i : Nat) :
    Decidable (Event r w j p q i) := by unfold Event; exact inferInstance

-- A hit on the transformed input yields an actual event no later on w.
theorem replay (h : p₀.addr (beacon w j₀ p q) n=j₀) :
    ∃ i, i≤n ∧ Event p₀ w j₀ p q i := by
  have g : (∃ i, i<n ∧ Event p₀ w j₀ p q i) ∨ ∀ i, i<n → ¬Event p₀ w j₀ p q i := by
    clear h
    induction n with
    | zero => exact .inr (fun i u => False.elim (Nat.not_lt_zero _ u))
    | succ k ih =>
      by_cases a : Event p₀ w j₀ p q k
      · exact .inl ⟨k,Nat.lt_succ_self _,a⟩
      rcases ih with ⟨r,b,e⟩|b
      · exact .inl ⟨r,Nat.lt_succ_of_lt b,e⟩
      right
      intro i v
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with t|t
      · exact t.symm ▸ a
      exact b i t
  rcases g with ⟨i,u,v⟩|b
  · exact ⟨i,Nat.le_of_lt u,v⟩
  have e : Identical (sample w (p₀.addr w)) (sample (beacon w j₀ p q) (p₀.addr w)) n := by
    intro i t
    have f : p₀.addr w i≠j₀ := fun u => b i t (.inl u)
    have g : ¬Separates w p q (p₀.addr w i) := fun u => b i t (.inr u)
    dsimp only [sample,beacon]
    rw [if_neg f,if_neg f,if_neg f,if_neg f,if_neg g,if_neg g]
    exact ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨n,Nat.le_refl _,.inl ?_⟩
  unfold addr
  rw [indistinguishable p₀ e]
  exact h

theorem simulate (g : Finds p₀) : Fair p₀ := by
  intro w j p q h
  obtain ⟨n,t⟩ := g _ _ _ _ h (isolated w j p q)
  obtain ⟨i,_,e⟩ := replay t
  exact ⟨i,e⟩

theorem beacon_iff : Universal p₀ ↔ Finds p₀ :=
  ⟨fun u => forced (upper_test u),fun g => all_iff.mpr (simulate g)⟩

theorem upper_iff : Universal p₀ ↔ UpperOnly p₀ :=
  ⟨upper_test,fun g => beacon_iff.mpr (forced g)⟩

#print axioms genuine
#print axioms upper_test
#print axioms forced
#print axioms isolated
#print axioms replay
#print axioms simulate
#print axioms beacon_iff
#print axioms upper_iff
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
