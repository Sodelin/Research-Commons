import SpikeFeed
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

-- Two positive enumerators are supplied. No response is required on equality.
structure Tests (T : Point) where
  left : Value → Nat → Bool
  right : Value → Nat → Bool
  lower : ∀ p, T.L p ↔ ∃ n, left p n = true
  upper : ∀ q, T.U q ↔ ∃ n, right q n = true

def Locator (T : Point) := ∀ p q, lt p q → PSum (T.L p) (T.U q)

def probe (d : Tests T) : Locator T := by
  intro p q e
  let P := fun n => d.left p n = true ∨ d.right q n = true
  have ok : ∃ n, P n := by
    rcases T.core.locate _ _ e with h|h
    · obtain ⟨n,i⟩ := (d.lower p).mp h
      exact ⟨n,.inl i⟩
    obtain ⟨n,i⟩ := (d.upper q).mp h
    exact ⟨n,.inr i⟩
  let t := locate (P:=P) (fun _ => by unfold P; exact inferInstance) ok
  by_cases l : d.left p t.val = true
  · exact .inl ((d.lower p).mpr ⟨_,l⟩)
  exact .inr ((d.upper q).mpr ⟨_,t.property.resolve_left l⟩)

def UpperHit (s : Nat → Value) (p : Value) (n : Nat) := Sep (stage n) (s n) p

def decideUpper (s : Nat → Value) (p : Value) (n : Nat) : Decidable (UpperHit s p n) := by
  unfold UpperHit RelationalTail.Sep
  exact inferInstance

theorem detect_upper (e : Tape T s) (p : Value) : T.U p ↔ ∃ n, UpperHit s p n := by
  constructor
  · intro u
    obtain ⟨k,hk,i,v⟩ := RealGrid.upper u
    obtain ⟨n,r⟩ := oneRep (mulPos (SignedOrderCore.positive 1) hk)
    have g : 2*k=stage n := r
    obtain ⟨j,d⟩ := e n
    obtain ⟨x,w⟩ := RealGrid.supply T (i+j)
    have t := (d _ (lower_cutoff (Nat.le_add_left _ _) w)).2
    have h : ¬Sep (stage n) x (s n) := by
      intro bad
      exact t ((RelationalTail.split bad x).resolve_left
        (fun b => noLt (refl _) (RelationalTail.pos (mulPos (SignedOrderCore.positive 1)
          (SignedOrderCore.positive n)) b)))
    rw [←g] at h
    refine ⟨n,?_⟩
    unfold UpperHit
    rw [←g]
    exact (RelationalTail.split (v x (lower_cutoff (Nat.le_add_right _ _) w)) (s n)).resolve_left h
  rintro ⟨n,t⟩
  obtain ⟨i,f⟩ := e n
  exact (RealGrid.tests T p).2.mp ⟨_,mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n),i,
    fun x g => (RelationalTail.split t x).resolve_left (f x g).1⟩

def enumerate (e : Tape T s) : Tests T where
  left p n := @decide (Hit s p n) (decideHit s p n)
  right q n := @decide (UpperHit s q n) (decideUpper s q n)
  lower p := by
    apply (detect e p).trans
    exact ⟨fun ⟨n,h⟩ => ⟨n,@decide_eq_true _ (decideHit s p n) h⟩,
      fun ⟨n,h⟩ => ⟨n,@of_decide_eq_true _ (decideHit s p n) h⟩⟩
  upper q := by
    apply (detect_upper e q).trans
    exact ⟨fun ⟨n,h⟩ => ⟨n,@decide_eq_true _ (decideUpper s q n) h⟩,
      fun ⟨n,h⟩ => ⟨n,@of_decide_eq_true _ (decideUpper s q n) h⟩⟩

#print axioms probe
#print axioms decideUpper
#print axioms detect_upper
#print axioms enumerate
end Binary
end Stair
end Twin
end Spike.Stack
