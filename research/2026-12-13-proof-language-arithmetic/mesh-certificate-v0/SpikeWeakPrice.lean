import SpikeSplitCost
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


-- The test predicate comes with a Type-valued decision at each index.
-- No move from Prop decidability to computational data is needed.
def DataMarkov := ∀ P : Nat → Prop, (∀ n, Decidable (P n)) →
  (¬¬∃ n, P n) → ∃ n, P n

def DataWLPO := ∀ P : Nat → Prop, (∀ n, Decidable (P n)) →
  (¬¬∃ n, P n) ∨ ¬∃ n, P n

def Visits (r : Query S₀) (w : Wire) (j : Nat) := ∃ i, r.addr w i=j

theorem avoided (h : Fair p₀) (a : ¬ Visits p₀ w j₀) : Live (record p₀ w) := by
  intro p q t
  obtain ⟨i,e⟩ := h w j₀ p q t
  exact ⟨i,e.resolve_left (fun u => a ⟨_,u⟩)⟩

-- Exact time law on the already certified fair relay. A signal at m
-- causes a visit on every odd turn 2i+1 with i≥m, including i=m.
theorem odd_test (d : ∀ n, Decidable (B₀ n)) (i : Nat) :
    relay.addr (simulation d) (i+i+1)=0 ↔ ∃ m, m≤i ∧ B₀ m := by
  rw [odd]
  rcases checked d (i+1) with ⟨t,u⟩|⟨j,t,f,b⟩
  · have h : atRow (simulation d) i :=
      ⟨rfl,by dsimp only [simulation];rw [t];rfl,narrow _⟩
    rw [if_pos h]
    exact ⟨fun e => (nomatch e),fun ⟨m,s,v⟩ => False.elim (u m (Nat.lt_succ_of_le s) v)⟩
  have h : ¬atRow (simulation d) i := by
    intro a
    have g := a.2.1
    change (scan d (i+1)).isNone=true at g
    rw [t] at g
    contradiction
  rw [if_neg h]
  exact ⟨fun _ => ⟨j,Nat.le_of_lt_succ f,b.1⟩,fun _ => rfl⟩

theorem visit_iff (d : ∀ n, Decidable (B₀ n)) :
    Visits relay (simulation d) 0 ↔ ∃ m, B₀ m :=
  ⟨hit_signal d,fun ⟨i,g⟩ => ⟨_,(odd_test d i).mpr ⟨i,Nat.le_refl _,g⟩⟩⟩

theorem silent_iff (d : ∀ n, Decidable (B₀ n)) :
    Live (record relay (simulation d)) ↔ ¬∃ m, B₀ m :=
  ⟨live_quiet d,fun h => avoided (j₀:=0) fair (fun u => h (hit_signal d u))⟩

def Recovery (r : Query S₀) :=
  ∀ w : Wire, ∀ j : Nat, ¬Live (record r w) → Visits r w j

def Weak (r : Query S₀) :=
  ∀ w : Wire, ∀ j : Nat, (¬¬ Visits r w j) ∨ Live (record r w)

def RecoverAll := ∀ S : Type, ∀ r : Query S, Fair r → Recovery r
def WeakAll := ∀ S : Type, ∀ r : Query S, Fair r → Weak r

theorem recover (m : DataMarkov) : RecoverAll := by
  intro S r h w j u
  exact m (fun i => r.addr w i=j) (fun _ => inferInstance)
    (fun e => u (avoided (j₀:=j) h e))

theorem weakSplit (m : DataWLPO) : WeakAll := by
  intro S r h w j
  exact (m (fun i => r.addr w i=j) (fun _ => inferInstance)).imp_right (avoided (j₀:=j) h)

-- Converse tests only one address of one fair policy and only wires
-- sound for zero. Liveness of a raw wire is not assumed.
def RecoverZero := ∀ P : Nat → Prop, ∀ d : ∀ i, Decidable (P i),
  ¬Live (record relay (simulation d)) → Visits relay (simulation d) 0

def WeakZero := ∀ P : Nat → Prop, ∀ d : ∀ i, Decidable (P i),
  (¬¬ Visits relay (simulation d) 0) ∨ Live (record relay (simulation d))

theorem markov_test : RecoverZero ↔ DataMarkov := by
  constructor
  · intro h P d u
    exact hit_signal d (h P d (fun v => u (live_quiet d v)))
  exact fun h _ d => recover h _ relay fair (simulation d) 0

theorem wlpo_test : WeakZero ↔ DataWLPO := by
  constructor
  · intro h P d
    exact (h P d).imp (fun g a => g (fun e => a (hit_signal d e))) (live_quiet d)
  exact fun h _ d => weakSplit h _ relay fair (simulation d) 0

theorem markov_price : RecoverAll ↔ DataMarkov :=
  ⟨fun g => markov_test.mp (fun _ d => g _ relay fair (simulation d) 0),recover⟩

theorem wlpo_price : WeakAll ↔ DataWLPO :=
  ⟨fun g => wlpo_test.mp (fun _ d => g _ relay fair (simulation d) 0),weakSplit⟩

-- Recovery is used globally to obtain Markov on the *address* test.
-- Live and Visits themselves need not be disjoint on arbitrary wires.
theorem combine : Factor ↔ RecoverAll ∧ WeakAll := by
  constructor
  · intro h
    exact ⟨fun _ r f w j u => (h _ r f w j).resolve_right u,
      fun _ r f w j => (h _ r f w j).imp_left (fun v a => a v)⟩
  rintro ⟨a,b⟩ S r f w j
  exact (b S r f w j).imp_left
    ((markov_price.mp a) (fun i => r.addr w i=j) (fun _ => inferInstance))

theorem decision_price : DataLPO ↔ DataMarkov ∧ DataWLPO :=
  price.symm.trans (combine.trans
    ⟨fun t => ⟨markov_price.mp t.1,wlpo_price.mp t.2⟩,
      fun t => ⟨recover t.1,weakSplit t.2⟩⟩)

-- The same relay witnesses both disjuncts on another wire, even at
-- address 0: the first probe misses the tie, so the next probe sees it.
theorem overlap :
    Accepted (dormant 0) ∧ Visits relay (dormant 0) 0 ∧ Live (record relay (dormant 0)) := by
  have d := intrinsic.mpr (show ∃ T,Gives (dormant 0) T from ⟨_,resting 0⟩)
  exact ⟨d,⟨1,rfl⟩,live fair d.live⟩

#print axioms overlap
#print axioms avoided
#print axioms odd_test
#print axioms visit_iff
#print axioms silent_iff
#print axioms recover
#print axioms weakSplit
#print axioms markov_test
#print axioms wlpo_test
#print axioms markov_price
#print axioms wlpo_price
#print axioms combine
#print axioms decision_price
end SplitCost
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
