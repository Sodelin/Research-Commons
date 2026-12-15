import SpikeContinue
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

variable {v' : Wire} {S₀ : Type}

theorem Identical.restrict (e : Identical w v' n) {i : Nat} (h : i≤n) :
    Identical w v' i := fun j u => e j (Nat.lt_of_lt_of_le u h)

theorem Identical.before (e : Identical w v' n) (h : Sound v' T) :
    ValidBefore w n T := by
  constructor
  · intro i u
    rw [(e _ u).1,(e _ u).2.2.1]
    exact h.1 i
  intro j u
  rw [(e _ u).2.1,(e _ u).2.2.2]
  exact h.2 j

-- Quantifying only over globally accepted indistinguishable continuations
-- is exact, even if unrestricted compatible points lack computational locators.
theorem accepted_test (hk : 0<k) :
    Safe w n k z ↔ ∀ v : Wire, Identical w v n → ∀ d : Accepted v,
      Tube k (guess (point d)) z := by
  refine ⟨fun b _ e d => b _ (e.before (sound d)),?_⟩
  intro h
  apply (rational_test hk).mpr
  intro x u
  obtain ⟨d,g⟩ := tied u
  have t := (ball hk).mp (h _ (agrees w n (tie x)) d)
  exact (ball hk).mpr ⟨(g _).1.mpr t.1,(g _).2.mpr t.2⟩

-- The state may be arbitrarily large. The protocol receives the entire
-- next row, including disabled fields, but cannot inspect the unseen tail.
structure Protocol (S : Type) where
  initial : S
  step : S → Nat → Value → Value → Bool → Bool → S
  stop : S → Nat → Option Value

namespace Protocol
variable {p₀ : Protocol S₀}

def state (p₀ : Protocol S₀) (w : Wire) : Nat → S₀
  | 0 => p₀.initial
  | i+1 => p₀.step (state p₀ w i) i (w.a i) (w.b i) (w.l i) (w.r i)

def First (p₀ : Protocol S₀) (w : Wire) (n : Nat) (z : Value) :=
  p₀.stop (p₀.state w n) n=some z ∧ ∀ i, i<n → p₀.stop (p₀.state w i) i=none

-- Only partial correctness is needed: if the first stop occurs on an
-- Accepted input, its own point must be inside the strict radius.
def Correct (p₀ : Protocol S₀) (k : Int) :=
  ∀ v : Wire, ∀ d : Accepted v, ∀ n z, First p₀ v n z → Tube k (guess (point d)) z

theorem same (p₀ : Protocol S₀) (e : Identical w v' n) :
    p₀.state w n=p₀.state v' n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    obtain ⟨a,b,l,r⟩ := e i (Nat.lt_succ_self i)
    change p₀.step (p₀.state w i) i _ _ _ _=p₀.step (p₀.state v' i) i _ _ _ _
    rw [ih (e.restrict (Nat.le_succ _)),a,b,l,r]

theorem First.transport (s : First p₀ w n z) (e : Identical w v' n) :
    First p₀ v' n z := by
  constructor
  · rw [←same p₀ e]
    exact s.1
  intro i h
  rw [←same p₀ (e.restrict (Nat.le_of_lt h))]
  exact s.2 i h

theorem guaranteed (hk : 0<k) (g : Correct p₀ k) (s : First p₀ w n z) :
    Safe w n k z :=
  (accepted_test hk).mpr (fun v e d => g v d n z (s.transport e))

theorem lower_bound (hk : 0<k) (g : Correct p₀ k) (s : First p₀ w n z)
    (v : ValidBefore w n T) : Optimal k (summary w n) :=
  (minimax hk v).mp ⟨_,guaranteed hk g s⟩

theorem fastest (hk : 0<k) (g : Correct p₀ k) (s : First p₀ w n z)
    (d : Accepted w) : (optimal d (start w) hk).out.index ≤ n :=
  (optimal d (start w) hk).earliest hk (before (sound d) n)
    (Nat.zero_le _) (guaranteed hk g s)

-- Attainment in exactly the same model as the lower bound.
def reader (k : Int) : Protocol Running where
  initial := ⟨none,none⟩
  step s i a b l r := push ⟨fun _ => a,fun _ => b,fun _ => l,fun _ => r⟩ i s
  stop s _ := if Optimal k s then some (center s) else none

theorem reader_state (w : Wire) (k : Int) (n : Nat) :
    (reader k).state w n=summary w n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change push w i ((reader k).state w i) = push w i (summary w i)
    rw [ih]

theorem correct (hk : 0<k) : Correct (reader k) k := by
  intro v d n z s
  have e := s.1
  rw [reader_state] at e
  change (if Optimal k (summary v n) then some (center (summary v n)) else none)=some z at e
  split at e
  next h =>
    rw [←Option.some.inj e]
    exact midpoint hk h _ (before (sound d) n)
  contradiction

theorem attained (hk : 0<k) (d : Accepted w) :
    let r := optimal d (start w) hk
    First (reader k) w r.out.index r.output := by
  let r := optimal d (start w) hk
  constructor
  · rw [reader_state,←r.out.valid]
    exact if_pos r.done
  intro i h
  rw [reader_state]
  exact if_neg (r.first _ (Nat.zero_le _) h)

#print axioms reader_state
#print axioms correct
#print axioms attained
#print axioms Identical.restrict
#print axioms Identical.before
#print axioms accepted_test
#print axioms same
#print axioms First.transport
#print axioms guaranteed
#print axioms lower_bound
#print axioms fastest
end Protocol
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
