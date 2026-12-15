import SpikeDeadline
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


-- k=2*den(p)*den(q) suffices. No assumption on candidate radii,
-- consistency, totality or liveness is made on the simulated input.
def Separates (w : Wire) (p q : Value) (i : Nat) :=
  (lt p (w.a i) ∧ w.l i=true) ∨ (lt (w.b i) q ∧ w.r i=true)

def Event (r : Query S₀) (w : Wire) (j : Nat) (p q : Value) (i : Nat) :=
  r.addr w i=j ∨ Separates (record r w) p q i

def Fair (r : Query S₀) :=
  ∀ w : Wire, ∀ j : Nat, ∀ p q : Value, lt p q → ∃ i, Event r w j p q i

theorem conflict_separates (a : le p x) (b : le x q) (e : Conflict w x n) :
    Separates w p q n := by
  rcases e with ⟨f,g⟩ | ⟨f,g⟩
  · exact .inl ⟨CutAudit.down (L:=(rat (w.a n)).L) (rat (w.a n)).core a g,f⟩
  exact .inr ⟨CutAudit.up (U:=(rat (w.b n)).U) (rat (w.b n)).core b g,f⟩

-- Any rational in the closed challenge interval works; the endpoint
-- p itself suffices. Thus no actual midpoint operation is necessary.
theorem byDeadline (g : Sufficient p₀ (2*(p.d*q.d))) (h : lt p q)
    (a : le p x) (b : le x q) (w : Wire) (j : Nat) :
    ∃ i, i<deadline g w x j ∧ Event p₀ w j p q i := by
  rcases dilemma g w x j with ⟨i,t,e⟩|⟨i,t,e⟩|u
  · exact ⟨i,t,.inl e⟩
  · exact ⟨i,t,.inr (conflict_separates a b e)⟩
  obtain ⟨i,t,e⟩ := strict_probe h u
  exact ⟨i,t,.inr e⟩

theorem asks (u : Universal p₀) : Fair p₀ := by
  intro w j p q h
  have e := mulPos (SignedOrderCore.positive 1) (mulPos p.pos q.pos)
  obtain ⟨i,_,f⟩ := byDeadline ((adaptive_iff e).mp (u _ e)) h (refl _) (weak h) w j
  exact ⟨i,f⟩

-- A single reported separator in the source suffices for that test.
theorem transfer (g : Fair p₀) (h : lt p q) (a : Separates w p q j₀) :
    ∃ i, Separates (record p₀ w) p q i := by
  obtain ⟨i,t|e⟩ := g w j₀ p q h
  · refine ⟨i,?_⟩
    dsimp only [Separates,record,sample]
    rw [t]
    exact a
  exact ⟨i,e⟩

theorem live (g : Fair p₀) (a : Live w) : Live (record p₀ w) := by
  intro p q h
  obtain ⟨j,t⟩ := a p q h
  exact transfer (w:=w) (j₀:=j) g h t

theorem all_iff : Universal p₀ ↔ Fair p₀ := by
  refine ⟨asks,fun g => cut_iff.mpr ?_⟩
  intro w d
  exact criterion.mpr ⟨live g d.live,
    fun i => (sound d).1 (p₀.addr w i),fun i => (sound d).2 (p₀.addr w i)⟩

#print axioms conflict_separates
#print axioms byDeadline
#print axioms asks
#print axioms transfer
#print axioms live
#print axioms all_iff
end Challenge
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
