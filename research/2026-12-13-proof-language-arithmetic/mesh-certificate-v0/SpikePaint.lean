import SpikeEvery
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}



open TubeDivision (WeakRun WeakDivisions Gauge)
open TubePatch (smaller larger)
variable {R : Gauge}



variable {I : Type} {F J : Data} {tag : I → Point} {cost : I → Value}
  {l₀ r₀ l₁ r₁ : Bool} {a₀ a₁ : Bool → Value} {U₀ U₁ : Bool → I → Prop}
  {H₀ H₁ : I → Prop} {d e : Value}

-- Finite, un-repeated selections from an arbitrary index type.
-- There is no equality decider on sources or completed marks.
inductive Packet (cost : I → Value) : (I → Prop) → Value → Prop where
  | empty : Packet cost (fun _ => False) (atom 0)
  | sing (i : I) : Packet cost (fun x => x=i) (cost i)
  | pair {P Q x y} : Packet cost P x → Packet cost Q y →
      (∀ i, P i → Q i → False) → Packet cost (fun i => P i ∨ Q i) (add x y)

def Bounded (cost : I → Value) (e : Value) :=
  ∀ P x, Packet cost P x → le x e

def Paint (tag : I → Point) (cost : I → Value) (X Y : Point)
    (l r : Bool) (U : Bool → I → Prop) (a : Bool → Value) :=
  ∀ c, Packet cost (U c) (a c) ∧
    ∀ i, U c i → Tagged X (tag i) Y ∧ (c≠l → less X (tag i)) ∧ (c≠r → less (tag i) Y)

def singleton (l : Bool) (P : I → Prop) (c : Bool) (i : I) :=
  if c=l then P i else False
def pay (l : Bool) (x : Value) (c : Bool) := if c=l then x else atom 0

theorem start (l : Bool) (p : Packet cost H₀ x) (t : Tagged X T Y)
    (g : ∀ i, H₀ i → CutHost.Same T (tag i)) :
    Paint tag cost X Y l l (singleton l H₀) (pay l x) := by
  intro c
  by_cases h : c=l
  · subst c
    cases l <;>
      exact ⟨p,fun i a => ⟨⟨fun _ v => ((g i a _).1.mp (t.1 _ v)),
        fun _ v => ((g i a _).2.mp (t.2 _ v))⟩,fun n => False.elim (n rfl),fun n => False.elim (n rfl)⟩⟩
  cases c <;> cases l <;> first
    | exact ⟨.empty,fun _ z => False.elim z⟩
    | exact False.elim (h rfl)

private theorem before (t : Tagged X T Y) (p : less A X) : less A T := by
  obtain ⟨x,h,g⟩ := p
  exact ⟨x,h,t.1 _ g⟩

private theorem after (t : Tagged X T Y) (p : less Y A) : less T A := by
  obtain ⟨x,h,g⟩ := p
  exact ⟨x,t.2 _ h,g⟩

theorem disjoint (p : Paint tag cost X Y l₀ r₀ U₀ a₀)
    (q : Paint tag cost Y Z (!r₀) r₁ U₁ a₁) (c : Bool) (i : I)
    (f : U₀ c i) (g : U₁ c i) : False := by
  obtain ⟨u,_,a⟩ := (p c).2 i f
  obtain ⟨v,b,_⟩ := (q c).2 i g
  by_cases h : c=r₀
  · subst c
    obtain ⟨x,y,t⟩ := b (by cases r₀ <;> decide)
    exact (tag i).core.apart _ t (u.2 _ y)
  obtain ⟨x,t,y⟩ := a h
  exact (tag i).core.apart _ (v.1 _ y) t

theorem paint (a : less X Y) (b : less Y Z) (p : Paint tag cost X Y l₀ r₀ U₀ a₀)
    (q : Paint tag cost Y Z (!r₀) r₁ U₁ a₁) :
    Paint tag cost X Z l₀ r₁ (fun c i => U₀ c i ∨ U₁ c i) (fun c => add (a₀ c) (a₁ c)) := by
  intro c
  refine ⟨.pair (p c).1 (q c).1 (disjoint p q c),?_⟩
  intro i e
  rcases e with f|g
  · obtain ⟨u,l,_⟩ := (p c).2 i f
    have t := after u b
    exact ⟨⟨u.1,fun _ v => CutHost.right.mp (CutHost.trans t (CutHost.right.mpr v))⟩,l,fun _ => t⟩
  obtain ⟨v,_,r⟩ := (q c).2 i g
  have t := before v a
  exact ⟨⟨fun _ u => CutHost.left.mp (CutHost.trans (CutHost.left.mpr u) t),v.2⟩,fun _ => t,r⟩

theorem positive_bill (n : ∀ i, 0≤(cost i).v) (p : Packet cost H₀ x) : 0≤x.v := by
  induction p with
  | empty => exact refl _
  | sing i => exact n i
  | @pair _ _ x y _ _ _ l r =>
    have h := orderJoin (rightScale y.pos l) (rightScale x.pos r)
    rw [zeroTimes,zeroTimes,Int.add_zero] at h
    exact h

#print axioms start
#print axioms disjoint
#print axioms paint
#print axioms positive_bill
end Spike.Stack
