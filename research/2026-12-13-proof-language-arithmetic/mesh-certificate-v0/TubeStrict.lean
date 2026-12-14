import TubeAttach
set_option autoImplicit false
namespace TubePatch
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

abbrev Field := Point → Family
variable {Q D : Field}
def trace (Q : Field) (x : Value) := Q (rat x)
def tags (D : Field) : NameGraph := fun x V => V = D (rat x)
def supplied (Q : Field) (a b : Value) := ∀ T, Inside a b T → Ready (Q T)

-- Literal two-point strict derivative of a represented primitive. The
-- mesh, graph closure, and canonical extension do not occur in it.
def Strict (Q D : Field) (a b : Value) :=
  ∀ T, Inside a b T → ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ X Y, Span a b X Y → Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      Close k (D T) (formed (guess X) (Q X) (guess Y) (Q Y))

theorem rat_in (ax : le a x) (xb : le x b) : Inside a b (rat x) :=
  ⟨fun _ h => smaller h ax,fun _ h => larger xb h⟩

theorem restrict_values (s : supplied Q a b) : Total (trace Q) a b :=
  fun _ h i => (s _ (rat_in h i)).1

theorem support (d : supplied D a b) : Domain (tags D) a b :=
  fun x _ _ ax xb l r => ⟨x,_,ax,xb,l,r,rfl,(d _ (rat_in ax xb)).1⟩

theorem bracket (h : Strict Q D a b) (i : Inside a b T) (hk : 0<k) :
    ∃ l r, T.L l ∧ T.U r ∧ ∀ x y, le a x → lt x y → le y b →
      lt l x → lt y r → Close k (quotient (trace Q) x y) (D T) := by
  obtain ⟨m,hm,f⟩ := h T i k hk
  obtain ⟨l,r,p,q,g⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  refine ⟨l,r,(RealGrid.tests _ _).1.mp p,(RealGrid.tests _ _).2.mp q,?_⟩
  intro x y ax xy yb lx yr
  have j : Span a b (rat x) (rat y) :=
    ⟨fun _ h => smaller h ax,CutHost.embed.mpr xy,fun _ h => larger yb h⟩
  exact reverse (f _ _ j (g _ (RealGrid.lower lx) (RealGrid.upper (smaller xy (weak yr))))
    (g _ (RealGrid.lower (smaller lx (weak xy))) (RealGrid.upper yr)))

theorem rational (h : Strict Q D a b) : Anchored (trace Q) (tags D) a b := by
  rintro t V l r ⟨e,_⟩ k hk
  obtain ⟨p,q,i,j,f⟩ := bracket h (rat_in l r) hk
  change V=D (rat t) at e
  rw [e]
  exact ⟨p,q,i,j,fun _ _ a b c d e _ => f _ _ a b c d e⟩

theorem at_center (h : Strict Q D a b) (i : Inside a b T) :
    DerivativeAt (trace Q) a b T (Q T) (D T) := by
  intro k hk
  obtain ⟨m,hm,f⟩ := h T i k hk
  have r := (RealGrid.ready T).2
  have near := close_of_agree ⟨r,r⟩ hm
  refine ⟨m,hm,?_⟩
  intro x ax xb v
  have j := rat_in ax xb
  exact ⟨fun e => f _ _ ⟨i.1,CutHost.right.mpr e,j.2⟩ near v,
    fun e => f _ _ ⟨j.1,CutHost.left.mpr e,i.2⟩ v near⟩

theorem pointwise (d : supplied D a b) (h : Strict Q D a b) : Pointwise (trace Q) a b := by
  intro T i k hk
  obtain ⟨l,r,p,q,f⟩ := bracket h i hk
  exact ⟨l,r,p,q,D T,(d T i).1,f⟩

def Recovers (Q D : Field) (a b : Value) :=
  Ready (solid (tags D) a b (rat a) (rat b)) ∧
  ∀ X Y, Inside a b X → Inside a b Y →
    Agree (difference (Q Y) (Q X)) (oriented (tags D) a b X Y) ∧
    ∀ p, (Lower (difference (Q Y) (Q X)) p ↔ Lower (oriented (tags D) a b X Y) p) ∧
         (Upper (difference (Q Y) (Q X)) p ↔ Upper (oriented (tags D) a b X Y) p)

theorem represented_pairs (ab : lt a b) (s : supplied Q a b) (d : supplied D a b)
    (h : Strict Q D a b) (c : Secants (trace Q) (tags D) a b) : Recovers Q D a b := by
  have t := restrict_values s
  have r := support d
  have f {X} (i : Inside a b X) :=
    bounded_at ab t i (s X i).1 (d X i) (at_center h i)
  exact ⟨(all_pairs ab t r c).1,fun X Y i j =>
    actual_pair ab t r c i j (s X i) (s Y j) (f i) (f j)⟩

theorem finite_ftc (ab : lt a b) (s : supplied Q a b) (d : supplied D a b)
    (h : Strict Q D a b) (f : Finite (trace Q) a b) : Recovers Q D a b :=
  represented_pairs ab s d h (secants (restrict_values s) (rational h) f)

theorem bar_ftc (ab : lt a b) (s : supplied Q a b) (d : supplied D a b)
    (h : Strict Q D a b) (bar : GaugeBar.Bar a b) : Recovers Q D a b :=
  represented_pairs ab s d h (from_bar (weak ab) (restrict_values s)
    (rational h) (pointwise d h) bar)

#print axioms bracket
#print axioms rational
#print axioms at_center
#print axioms pointwise
#print axioms represented_pairs
#print axioms finite_ftc
#print axioms bar_ftc
end TubePatch
