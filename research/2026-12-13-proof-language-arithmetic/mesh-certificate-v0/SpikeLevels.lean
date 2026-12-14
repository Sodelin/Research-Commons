import SpikeOverlay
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


variable {G' : Link}

open RationalProgram.Fixed (optimal interior index select selected)

-- Both the finite-subsum budget and the type of exceptional sources
-- may depend on the requested vertical tolerance.
def Level (F J : Data) (e : Value) (hj : 0<j) :=
  ∃ I : Type, ∃ tag : I → Point, ∃ cost : I → Value, ∃ G : Link,
    Matches F J G ∧ (∀ i, 0≤(cost i).v) ∧ Bounded cost e ∧ Claim G tag cost hj

def Levels (F J : Data) := ∀ j, ∀ hj : 0<j, ∃ e, Level F J e hj

theorem step (hk : 0<k) (hj : 0<j) (d : Level F J e hj)
    (h : Mesh F k X Y S) :
    ∃ U, Mesh J k X Y U ∧ Dual S U X Y (add e e) hk hj := by
  obtain ⟨_,_,_,_,m,r,b,g⟩ := d
  obtain ⟨U,p⟩ := align m h
  exact ⟨U,(meshes p).2,estimate hk hj r b g p⟩

theorem chain (p : Near (2*k) x y) (q : Near (2*k) y z) : Near k x z :=
  ⟨fun h => (RelationalTail.split h y).elim p.1 q.1,
    fun h => (RelationalTail.split h y).elim q.2 p.2⟩

-- Uniform for every pair of represented endpoints in (a,b) at once.
theorem approximate (ab : lt a b) (hm : 0<m)
    (d : Level F J e (positive (tol a b m)))
    (cost : 2*twice2 m*(add e e).v < stage n * (add e e).d) (fine : twice2 m ≤ stage n)
    (ax : X.L a) (yb : Y.U b) (h : ordinary F X Y n v) :
    ∃ w, ordinary J X Y n w ∧ Near m v w := by
  obtain ⟨S,p,i,c⟩ := h
  obtain ⟨U,q,r⟩ := step (positive n) (positive _) d p
  obtain ⟨w,l,t⟩ := TubeDivision.possible (ready q) (positive n)
  obtain ⟨u,g⟩ := r (i+l)
  obtain ⟨j,f'⟩ := RealGrid.left ax
  obtain ⟨o,f⟩ := RealGrid.right yb
  obtain ⟨x,hx⟩ := RealGrid.supply X (j+u)
  obtain ⟨y,hy⟩ := RealGrid.supply Y (o+u)
  obtain ⟨v',w',s,h',pad⟩ := g x y (lower_cutoff (Nat.le_add_left _ _) hx)
    (lower_cutoff (Nat.le_add_left _ _) hy)
  have i' := mulPos (positive 1) hm
  have p' : 0<twice2 m := mulPos (positive 1) i'
  have j' := mulPos (positive 1) p'
  have width := interior j' (weak (f' _ (lower_cutoff (Nat.le_add_right _ _) hx)))
    (weak (f _ (lower_cutoff (Nat.le_add_right _ _) hy))) (optimal ab j').1.2
  rw [timesComm x.d y.d] at width
  have a' := small (positive _) (positive _) p' width cost pad
  have b' := RationalProgram.clip p' fine (t _ (lower_cutoff (Nat.le_add_left _ _) h'))
  have b := rightScale i' (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at b
  have z := RationalProgram.clip i' (tri b fine) (c _ (lower_cutoff (Nat.le_add_right _ _) s))
  exact ⟨w,⟨U,q,l,t⟩,chain z (chain a' ⟨b'.2,b'.1⟩)⟩

def cutoff (e : Value) (m : Int) :=
  let A := 2*twice2 m*(add e e).v
  let n := if 0<A then select A (add e e).d (A/(add e e).d).toNat else 0
  n + (twice2 m).toNat

theorem threshold (e : Value) (hm : 0<m) (h : cutoff e m ≤ n) :
    2*twice2 m*(add e e).v < stage n*(add e e).d ∧ twice2 m ≤ stage n := by
  let A := 2*twice2 m*(add e e).v
  let r := if 0<A then select A (add e e).d (A/(add e e).d).toNat else 0
  constructor
  · have s : A < stage r*(add e e).d := by
      unfold r
      by_cases p : 0<A
      · rw [if_pos p]
        exact (selected p (add e e).pos _).2
      exact weakStrict (order p) (mulPos (positive _) (add e e).pos)
    exact tri s (rightScale (add e e).pos (stageLe (Nat.le_trans (Nat.le_add_right r _) h)))
  have p : 0<twice2 m := mulPos (positive 1) (mulPos (positive 1) hm)
  have u : twice2 m < stage (twice2 m).toNat := by
    unfold stage
    rw [RationalProgram.recast p]
    exact refl _
  exact tri (weak u) (stageLe (Nat.le_trans (Nat.le_add_left _ r) h))


theorem uniform (ab : lt a b) (h : Levels F J) (hm : 0<m) :
    ∃ i, ∀ X Y : Point, X.L a → Y.U b → ∀ n, i≤n → ∀ v, ordinary F X Y n v →
      ∃ w, ordinary J X Y n w ∧ Near m v w := by
  obtain ⟨D,d⟩ := h _ (positive (tol a b m))
  refine ⟨cutoff D m,?_⟩
  intro X Y l r n e
  obtain ⟨s,t⟩ := threshold D hm e
  exact fun _ p => approximate ab hm d s t l r p

theorem transfer (h : Levels F J) (s : Supply (ordinary F X Y))
    (c : Cauchy (ordinary J X Y)) :
    Ready (ordinary F X Y) ∧ Ready (ordinary J X Y) ∧
    Agree (ordinary F X Y) (ordinary J X Y) ∧
    ∀ p, (Lower (ordinary F X Y) p ↔ Lower (ordinary J X Y) p) ∧
         (Upper (ordinary F X Y) p ↔ Upper (ordinary J X Y) p) := by
  obtain ⟨a,l⟩ := X.left
  obtain ⟨b,r⟩ := Y.right
  obtain ⟨_,_,_,_,e,_⟩ := s 0
  obtain ⟨p,g,j⟩ := ordered e
  have ab := smaller (CutAudit.separated X.core l g) (weak (CutAudit.separated Y.core j r))
  have t : Supply (ordinary J X Y) := by
    intro n
    obtain ⟨i,f⟩ := uniform ab h (positive 0)
    obtain ⟨v,o,b,u⟩ := s (n+i)
    obtain ⟨w,q,_⟩ := f _ _ l r _ (Nat.le_trans (Nat.le_add_left _ _) b) _ u
    exact ⟨w,o,Nat.le_trans (Nat.le_add_right _ _) b,q⟩
  have z (k : Int) (hk : 0<k) : Close k (ordinary F X Y) (ordinary J X Y) := by
    have d := mulPos (positive 1) hk
    obtain ⟨i,f⟩ := uniform ab h d
    obtain ⟨o,e⟩ := c _ d
    refine ⟨i+o,?_⟩
    rintro v w ⟨u,g,p⟩ y
    obtain ⟨v',q,b'⟩ := f _ _ l r _ (Nat.le_trans (Nat.le_add_right _ _) g) _ p
    have a' : Late (ordinary J X Y) o v' := ⟨_,Nat.le_trans (Nat.le_add_left _ _) g,q⟩
    have j' := lower_cutoff (Nat.le_add_left _ _) y
    exact chain b' ⟨e _ _ j' a',e _ _ a' j'⟩
  have a' : Agree (ordinary F X Y) (ordinary J X Y) := by
    constructor <;> intro k hk <;> obtain ⟨n,f⟩ := z _ hk
    · exact ⟨n,fun _ _ p q => (f _ _ p q).2⟩
    exact ⟨n,fun _ _ p q => (f _ _ q p).1⟩
  exact ⟨⟨s,WeakAnchored.through t a'.1 a'.2⟩,⟨t,c⟩,a',FixedSorted.both s t a'⟩

#print axioms uniform
#print axioms transfer
#print axioms step
#print axioms approximate
#print axioms threshold
end Spike.Stack
