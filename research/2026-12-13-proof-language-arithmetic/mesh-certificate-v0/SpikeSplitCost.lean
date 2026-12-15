import SpikeRelay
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

-- Every simulated stream is sound for zero. Omit upper report j
-- exactly when some signal has appeared at an index strictly below j.
def simulation (d : ∀ n, Decidable (B₀ n)) : Wire where
  a _ := zero
  b := RateMarkov.unit
  l _ := true
  r j := (scan d j).isNone

theorem zero_lt (i : Nat) : lt zero (RateMarkov.unit i) := by
  unfold lt zero atom RateMarkov.unit
  dsimp
  rw [zeroTimes]
  exact SignedOrderCore.positive 0

theorem valid (d : ∀ n, Decidable (B₀ n)) : Sound (simulation d) (rat zero) :=
  ⟨fun _ _ => noLt (refl _),fun i _ => noLt (weak (zero_lt i))⟩

theorem narrow (i : Nat) : ¬Sep (stage i) zero (RateMarkov.unit (i+1)) := by
  intro e
  dsimp only [RelationalTail.Sep,zero,atom,RateMarkov.unit] at e
  rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
    timesComm _ 1,Int.one_mul] at e
  exact noLt e (refl _)

theorem parity (n : Nat) : ∃ i, n=i+i ∨ n=i+i+1 := by
  induction n with
  | zero => exact ⟨0,.inl rfl⟩
  | succ n ih =>
    obtain ⟨i,g|g⟩ := ih
    · exact ⟨i,.inr (congrArg Nat.succ g)⟩
    refine ⟨i+1,.inl ?_⟩
    change n.succ=i.succ+i.succ
    rw [g,Nat.succ_add i i.succ]
    rfl

theorem hit_signal (d : ∀ n, Decidable (B₀ n))
    (v : ∃ i, relay.addr (simulation d) i=0) : ∃ i, B₀ i := by
  obtain ⟨n,f⟩ := v
  obtain ⟨i,g|g⟩ := parity n
  · rw [g,even] at f
    contradiction
  rw [g,odd] at f
  rcases checked d (i+1) with ⟨t,_⟩|⟨j,_,_,u⟩
  · have h : atRow (simulation d) i :=
      ⟨rfl,by dsimp only [simulation];rw [t];rfl,narrow _⟩
    rw [if_pos h] at f
    contradiction
  exact ⟨j,u.1⟩

theorem smaller {i j : Nat} (h : lt (RateMarkov.unit j) (RateMarkov.unit i)) :
    i<j := by
  apply Nat.lt_of_not_ge
  intro e
  dsimp only [lt,RateMarkov.unit] at h
  rw [Int.one_mul,Int.one_mul] at h
  have m := Nat.succ_le_succ e
  have p : Int.ofNat (j+1)+Int.ofNat ((i+1)-(j+1))=Int.ofNat (i+1) :=
    congrArg Int.ofNat (cut m)
  apply noLt _ h
  change Int.NonNeg (Int.ofNat (i+1)-Int.ofNat (j+1))
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem live_quiet (d : ∀ n, Decidable (B₀ n))
    (v : Live (sample (simulation d) path)) : ¬∃ n, B₀ n := by
  rintro ⟨n,g⟩
  obtain ⟨i,⟨l,_⟩|⟨a,b⟩⟩ := v _ _ (zero_lt n)
  · exact noLt (refl _) l
  have u : n<path i := smaller a
  change (scan d (path i)).isNone=true at b
  rcases checked d (path i) with ⟨_,q⟩|⟨j,t,_⟩
  · exact q n u g
  rw [t] at b
  contradiction

-- Only this one policy, address 0, and the sound simulations above.
def Restricted := ∀ P : Nat → Prop, ∀ d : ∀ n, Decidable (P n),
  (∃ i, relay.addr (simulation d) i=0) ∨ Live (record relay (simulation d))

theorem necessity (c : Restricted) : DataLPO := by
  intro P d
  exact (c P d).imp (hit_signal d) (live_quiet d)

theorem one_iff : Restricted ↔ DataLPO :=
  ⟨necessity,fun d _ e => factor d _ relay fair (simulation e) 0⟩

theorem split_iff : Split relay ↔ DataLPO :=
  ⟨fun h => necessity (fun _ d => h (simulation d) 0),fun d => factor d _ relay fair⟩

theorem price : Factor ↔ DataLPO :=
  ⟨fun h => split_iff.mp (h _ relay fair),factor⟩

#eval let w := simulation (B₀:=fun n => n=2) (fun _ => inferInstance)
      (relay.addr w 1, relay.addr w 3, relay.addr w 5, relay.addr w 7)
#print axioms zero_lt
#print axioms valid
#print axioms narrow
#print axioms parity
#print axioms hit_signal
#print axioms smaller
#print axioms live_quiet
#print axioms necessity
#print axioms one_iff
#print axioms split_iff
#print axioms price
end SplitCost
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
