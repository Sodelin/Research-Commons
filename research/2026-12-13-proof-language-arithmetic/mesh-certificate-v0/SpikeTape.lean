import SpikeSignal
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

-- A Type-valued stream with a checked error at every stage, not a
-- collection of merely existential point approximants.
def Tape (T : Point) (s : Nat → Value) :=
  ∀ n, Tube (2*stage n) (guess T) (s n)

def Hit (s : Nat → Value) (p : Value) (n : Nat) := Sep (stage n) p (s n)

def decideHit (s : Nat → Value) (p : Value) (n : Nat) : Decidable (Hit s p n) := by
  unfold Hit RelationalTail.Sep
  exact inferInstance

theorem detect (e : Tape T s) (p : Value) : T.L p ↔ ∃ n, Hit s p n := by
  constructor
  · intro l
    obtain ⟨k,hk,i,v⟩ := RealGrid.lower l
    obtain ⟨n,r⟩ := oneRep (mulPos (SignedOrderCore.positive 1) hk)
    have g : 2*k=stage n := r
    obtain ⟨j,d⟩ := e n
    obtain ⟨x,w⟩ := RealGrid.supply T (i+j)
    have t := (d _ (lower_cutoff (Nat.le_add_left _ _) w)).1
    have h : ¬Sep (stage n) (s n) x := by
      intro bad
      exact ((RelationalTail.split bad x).resolve_right
        (fun b => noLt (refl _) (RelationalTail.pos (mulPos (SignedOrderCore.positive 1)
          (SignedOrderCore.positive n)) b))) |> t
    rw [←g] at h
    refine ⟨n,?_⟩
    unfold Hit
    rw [←g]
    exact (RelationalTail.split (v x (lower_cutoff (Nat.le_add_right _ _) w)) (s n)).resolve_right h
  rintro ⟨n,t⟩
  obtain ⟨i,f⟩ := e n
  exact (RealGrid.tests T p).1.mp ⟨_,mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n),i,
    fun x g => (RelationalTail.split t x).resolve_right (f x g).2⟩

def DataLPO := ∀ P : Nat → Prop, (∀ n, Decidable (P n)) → (∃ n, P n) ∨ ¬∃ n, P n

theorem of_prop (h : SideCost.LPO) : DataLPO :=
  fun P d => h P (fun n => @Decidable.em (P n) (d n))

theorem decide_lower (h : DataLPO) (e : Tape T s) (p : Value) : T.L p ∨ ¬T.L p :=
  (h _ (decideHit s p)).imp (detect e p).mpr (fun t v => t ((detect e p).mp v))

def AllTapes := ∀ T s, T.L lo → T.U hi → Tape T s → ∃ Z, FromLeft step lo hi T Z

theorem all_tapes (h : DataLPO) : AllTapes :=
  fun _ _ l r e => (price l r).mpr (decide_lower h e zero)

#print axioms decideHit
#print axioms detect
#print axioms of_prop
#print axioms decide_lower
#print axioms all_tapes
end Binary
end Stair
end Twin
end Spike.Stack
