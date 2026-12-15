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

namespace SplitCost

-- The extra disjunction is outside the rational comparison quantifiers.
def Split (r : Query S₀) := ∀ w : Wire, ∀ j : Nat,
  (∃ i, r.addr w i=j) ∨ Live (record r w)

def Factor := ∀ S : Type, ∀ r : Query S, Fair r → Split r

theorem factor (d : DataLPO) : Factor := by
  intro S r g w j
  rcases d (fun i => r.addr w i=j) (fun _ => inferInstance) with t|t
  · exact .inl t
  right
  intro p q h
  obtain ⟨i,a⟩ := g w j p q h
  exact ⟨i,a.resolve_left (fun e => t ⟨i,e⟩)⟩

-- Reusable 2-turn blocks: at turn 2i query i+1; at turn 2i+1
-- query 0 if the previous row failed to supply width <1/(i+1).
-- Otherwise repeat i+1. No branch is required to terminate.
inductive Phase where
  | ask (i : Nat)
  | check (i : Nat) (good : Bool)

def Good (i : Nat) (a b : Value) (l r : Bool) :=
  l=true ∧ r=true ∧ ¬Sep (stage i) a b

instance goodTest (i : Nat) (a b : Value) (l r : Bool) :
    Decidable (Good i a b l r) := by unfold Good RelationalTail.Sep; exact inferInstance

def relay : Query Phase where
  initial := .ask 0
  address s _ := match s with
    | .ask i => i+1
    | .check i g => if g then i+1 else 0
  step s _ a b l r := match s with
    | .ask i => .check i (decide (Good i a b l r))
    | .check i _ => .ask (i+1)
  stop _ _ := none

def atRow (w : Wire) (i : Nat) :=
  Good i (w.a (i+1)) (w.b (i+1)) (w.l (i+1)) (w.r (i+1))

instance atTest (w : Wire) (i : Nat) : Decidable (atRow w i) := by
  unfold atRow;exact inferInstance

theorem blocks (w : Wire) (i : Nat) : relay.run w (i+i)=.ask i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.succ_add]
    change relay.run w (i+i+1+1)=_
    rw [run,run,ih]
    rfl

theorem even (w : Wire) (i : Nat) : relay.addr w (i+i)=i+1 := by
  unfold addr
  rw [blocks]
  rfl

theorem odd (w : Wire) (i : Nat) :
    relay.addr w (i+i+1)=(if atRow w i then i+1 else 0) := by
  unfold addr
  rw [run,blocks]
  change (if decide (atRow w i) then i+1 else 0)=_
  by_cases t : atRow w i
  · rw [if_pos t,decide_eq_true t];rfl
  rw [if_neg t,decide_eq_false t];rfl

theorem splits (h : lt p q) (hk : k=p.d*q.d) (t : ¬Sep k x y) :
    lt p x ∨ lt y q := by
  subst k
  by_cases a : p.v*x.d < x.v*p.d
  · exact .inl a
  by_cases b : y.v*q.d < q.v*y.d
  · exact .inr b
  have e := mulPos p.pos q.pos
  have g := scale e (show 1≤q.v*p.d-p.v*q.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at g
  have pq : Sep (p.d*q.d) p q := g
  exact False.elim (t (CutMesh.left e (order a) (CutMesh.right e (order b) pq)))

theorem fair : Fair relay := by
  intro w j p q h
  cases j with
  | succ i => exact ⟨_,.inl (even w i)⟩
  | zero =>
    obtain ⟨i,u⟩ := oneRep (mulPos p.pos q.pos)
    by_cases t : atRow w i
    · refine ⟨i+i,.inr ?_⟩
      dsimp only [Separates,record,sample]
      rw [even]
      exact (splits h u.symm t.2.2).imp (fun v => ⟨v,t.1⟩) (fun v => ⟨v,t.2.1⟩)
    refine ⟨i+i+1,.inl ?_⟩
    rw [odd,if_neg t]

theorem universal : Universal relay := all_iff.mpr fair

#print axioms factor
#print axioms blocks
#print axioms even
#print axioms odd
#print axioms splits
#print axioms fair
#print axioms universal
end SplitCost
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
