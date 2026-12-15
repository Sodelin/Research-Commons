import SpikeWeakPrice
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

-- Diagonal pairing with an explicit right inverse.
def walk : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => match walk n with
    | (a,0) => (0,a+1)
    | (a,b+1) => (a+1,b)

def first : Nat → Nat
  | 0 => 0
  | n+1 => first n+n+1

theorem across {n j : Nat} (h : walk n=(0,j)) (i k : Nat) (e : i+k=j) :
    walk (n+i)=(i,k) := by
  induction i generalizing k with
  | zero => rw [Nat.zero_add] at e; subst j;exact h
  | succ i ih =>
    have t : i+(k+1)=j := by rw [Nat.succ_add] at e; exact e
    change walk (n+i+1)=(i+1,k)
    rw [walk,ih _ t]

theorem begins (n : Nat) : walk (first n)=(0,n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [first,walk,across ih n 0 rfl]

def code (i j : Nat) := first (i+j)+i

theorem decoded (i j : Nat) : walk (code i j)=(i,j) :=
  across (begins _) i j rfl

-- At block n read odd address 2n+1. For (a,j)=walk n, query
-- address 2a unless the odd report itself certifies short width at j.
def relay2 : Query Phase where
  initial := .ask 0
  address s _ := match s with
    | .ask i => i+i+1
    | .check i g => if g then i+i+1 else (walk i).1+(walk i).1
  step s _ a b l r := match s with
    | .ask i => .check i (decide (Good (walk i).2 a b l r))
    | .check i _ => .ask (i+1)
  stop _ _ := none

def supplied (w : Wire) (i : Nat) :=
  let j := i+i+1
  Good (walk i).2 (w.a j) (w.b j) (w.l j) (w.r j)

instance atTest2 (w : Wire) (i : Nat) : Decidable (supplied w i) := by
  unfold supplied;exact inferInstance

theorem blocks2 (w : Wire) (i : Nat) : relay2.run w (i+i)=.ask i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.succ_add]
    change relay2.run w (i+i+1+1)=_
    rw [run,run,ih]
    rfl

theorem even2 (w : Wire) (i : Nat) : relay2.addr w (i+i)=i+i+1 := by
  unfold addr; rw [blocks2];rfl

theorem odd2 (w : Wire) (i : Nat) :
    relay2.addr w (i+i+1)=(if supplied w i then i+i+1 else (walk i).1+(walk i).1) := by
  unfold addr
  rw [run,blocks2]
  change (if decide (supplied w i) then i+i+1 else (walk i).1+(walk i).1)=_
  by_cases t : supplied w i
  · rw [if_pos t,decide_eq_true t];rfl
  rw [if_neg t,decide_eq_false t];rfl

theorem fair2 : Fair relay2 := by
  intro w j p q h
  obtain ⟨a,e|e⟩ := parity j
  · subst j
    obtain ⟨i,u⟩ := oneRep (mulPos p.pos q.pos)
    let n := code a i
    have d : walk n=(a,i) := decoded _ _
    by_cases t : supplied w n
    · refine ⟨n+n,.inr ?_⟩
      dsimp only [Separates,record,sample]
      rw [even2]
      have v : stage (walk n).2 = p.d*q.d := by rw [d]; exact u.symm
      exact (splits h v t.2.2).imp (fun z => ⟨z,t.1⟩) (fun z => ⟨z,t.2.1⟩)
    refine ⟨n+n+1,.inl ?_⟩
    rw [odd2,if_neg t,d]
  subst j
  exact ⟨_,.inl (even2 w a)⟩

def Global (r : Query S₀) := ∀ w : Wire, Covers (r.addr w) ∨ Live (record r w)
def Promote := ∀ S : Type, ∀ r : Query S, Fair r → Global r
def Rows (b : Nat → Nat → Bool) := ∀ i, ∃ j, b i j=true
def Columns (b : Nat → Nat → Bool) := ∀ n, ∃ i j, n≤j ∧ b i j=false
def Principle := ∀ b, Rows b ∨ Columns b

#eval (walk 0,walk 1,walk 2,walk 3,walk 4,walk 5,code 1 1)
#print axioms across
#print axioms begins
#print axioms decoded
#print axioms blocks2
#print axioms even2
#print axioms odd2
#print axioms fair2
end Matrix
end SplitCost
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
