import TubeMatch
set_option autoImplicit false
namespace TubeDivision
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


variable {R : Gauge}

-- The weak version accepts RealGrid.Tagged with NO case certificate.
-- Work at twice the slope precision to transport identical real values.
inductive WeakRun (R : Gauge) (k : Int) : Point → Point → Family → Prop where
  | leaf {X Y T Z m} : less X Y → Tagged X T Y → R (2*k) T Z m → 0<m →
      Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      WeakRun R k X Y (score X Y Z)
  | join {X T Y S U} : WeakRun R k X T S → WeakRun R k T Y U → WeakRun R k X Y (pair S U)

def Respect (Q : Field) (a b : Value) :=
  ∀ X Y, Inside a b X → Inside a b Y → CutHost.Same X Y → Agree (Q X) (Q Y)

theorem guess_same (h : CutHost.Same X Y) : Agree (guess X) (guess Y) := by
  apply (RelationalTail.same_iff (RealGrid.supply X) (RealGrid.supply Y)
    (RealGrid.ready X).2 (RealGrid.ready Y).2).mpr
  exact fun p => (RealGrid.tests X p).1.trans (((h p).1).trans (RealGrid.tests Y p).1.symm)

private theorem reflex (X : Point) : CutHost.Same X X :=
  fun _ => ⟨Iff.rfl,Iff.rfl⟩

theorem transport (s : supplied Q a b) (c : Respect Q a b) (hk : 0<k)
    (e : Span a b X Y) (f : Span a b A B) (x : CutHost.Same X A) (y : CutHost.Same Y B)
    (u : Close (2*k) (guess Z) (formed (guess X) (Q X) (guess Y) (Q Y))) :
    Close k (guess Z) (formed (guess A) (Q A) (guess B) (Q B)) := by
  obtain ⟨i,j⟩ := TubeSlope.endpoints e
  obtain ⟨l,r⟩ := TubeSlope.endpoints f
  have p := s X i
  have q := s Y j
  have g := PrimitiveRecode.congr (RealGrid.supply X) (RealGrid.supply Y) p.1 q.1
    (RealGrid.ready X).2 (RealGrid.ready Y).2 p.2 q.2 (WindowRate.wide e.2.1)
    (guess_same x) (guess_same y) (c _ _ i l x) (c _ _ j r y)
  exact NamedContinuity.join (WindowRate.formed_ready p q e.2.1).1 u
    (close_of_agree g (mulPos (positive 1) hk))

theorem weak_order (r : WeakRun R k X Y S) : less X Y := by
  induction r with
  | leaf h => exact h
  | join _ _ l r => exact CutHost.trans l r

-- There is no use of decidable equality, side selection, or trichotomy.
theorem not_excluded (s : supplied Q a b) (c : Respect Q a b)
    (d : Sound Q R a b) (hk : 0<k) (e : Span a b X Y) (r : WeakRun R k X Y S) :
    ¬¬Ledger Q k X Y S := by
  induction r with
  | @leaf X Y T Z m h i g hm x y =>
    intro bad
    have dk := mulPos (positive 1) hk
    have z := rightScale hk (show (1:Int) ≤ 2 from by decide)
    rw [Int.one_mul] at z
    obtain ⟨l,o⟩ := d _ dk _ _ _ g hm
    have tx : ¬less T X := fun ⟨p,t,u⟩ => T.core.apart p (i.1 p u) t
    have yt : ¬less Y T := fun ⟨p,u,t⟩ => T.core.apart p t (i.2 p u)
    have xt : ¬¬less X T := by
      intro w
      have eq := CutHost.tight tx w
      obtain ⟨p,r',u⟩ := e.2.1
      have ty : Span a b T Y := ⟨fun _ q => i.1 _ (e.1 _ q),
        ⟨p,(eq p).2.mpr r',u⟩,e.2.2⟩
      exact bad (.leaf h (transport s c hk ty e eq (reflex _) (o _ ty y)))
    have ty : ¬¬less T Y := by
      intro w
      have eq := CutHost.tight w yt
      obtain ⟨p,r',u⟩ := e.2.1
      have j : Span a b X T := ⟨e.1,⟨p,r',(eq p).1.mpr u⟩,fun _ q => i.2 _ (e.2.2 _ q)⟩
      exact bad (.leaf h (transport s c hk j e (reflex _) eq (l _ j x)))
    apply xt
    intro u
    apply ty
    intro v
    obtain ⟨a',b'⟩ := within e u v
    exact bad (.split u v (s _ (TubeSlope.endpoints a').2).1
      (NamedContinuity.clip hk z (l _ a' x)) (NamedContinuity.clip hk z (o _ b' y)))
  | join x y f g =>
    obtain ⟨l,r⟩ := within e (weak_order x) (weak_order y)
    exact fun bad => f l (fun u => g r (fun v => bad (.join (s _ (TubeSlope.endpoints l).2).1 u v)))

#print axioms guess_same
#print axioms transport
#print axioms weak_order
#print axioms not_excluded
end TubeDivision
