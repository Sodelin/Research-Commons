import TubeSettle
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

abbrev Gauge := Int → Point → Point → Int → Prop
variable {R : Gauge}

-- A radius is local to one completed tag and one completed ordinate.
-- Endpoint tags are explicitly permitted, including at either outer end.
def Incident (X T Y : Point) :=
  T=X ∨ T=Y ∨ (less X T ∧ less T Y)

inductive Run (R : Gauge) (k : Int) : Point → Point → Family → Prop where
  | leaf {X Y T Z m} : less X Y → Incident X T Y → R k T Z m → 0<m →
      Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      Run R k X Y (score X Y Z)
  | join {X T Y S U} : Run R k X T S → Run R k T Y U → Run R k X Y (pair S U)

-- The local test has one end anchored at T. No non-centred secant
-- or comparison of values of the derivative at different tags.
def Sound (Q : Field) (R : Gauge) (a b : Value) :=
  ∀ k, 0<k → ∀ T Z m, R k T Z m → 0<m →
    (∀ X, Span a b X T → Close m (guess T) (guess X) →
      Close k (guess Z) (formed (guess X) (Q X) (guess T) (Q T))) ∧
    (∀ Y, Span a b T Y → Close m (guess T) (guess Y) →
      Close k (guess Z) (formed (guess T) (Q T) (guess Y) (Q Y)))

def Present (Q : Field) (a b : Value) := ∀ T, Inside a b T → Supply (Q T)

theorem run_order (r : Run R k X Y S) : less X Y := by
  induction r with
  | leaf h => exact h
  | join _ _ l r => exact CutHost.trans l r

theorem tagged (h : less X Y) (f : Incident X T Y) : Tagged X T Y := by
  have z {X Y : Point} (i : less X Y) : ∀ p, X.L p → Y.L p :=
    fun _ u => CutHost.left.mp (CutHost.trans (CutHost.left.mpr u) i)
  have r {X Y : Point} (i : less X Y) : ∀ p, Y.U p → X.U p :=
    fun _ u => CutHost.right.mp (CutHost.trans i (CutHost.right.mpr u))
  rcases f with rfl|rfl|⟨l,g⟩
  · exact ⟨fun _ e => e,r h⟩
  · exact ⟨z h,fun _ e => e⟩
  exact ⟨z l,r g⟩

theorem within (e : Span a b X Y) (l : less X T) (r : less T Y) :
    Span a b X T ∧ Span a b T Y := by
  have t := tagged e.2.1 (show Incident X T Y from .inr (.inr ⟨l,r⟩))
  exact ⟨⟨e.1,l,fun _ z => t.2 _ (e.2.2 _ z)⟩,⟨fun _ z => t.1 _ (e.1 _ z),r,e.2.2⟩⟩

theorem ledger (s : Present Q a b) (d : Sound Q R a b) (hk : 0<k)
    (e : Span a b X Y) (r : Run R k X Y S) : Ledger Q k X Y S := by
  induction r with
  | leaf h i g hm x y =>
    obtain ⟨l,o⟩ := d _ hk _ _ _ g hm
    rcases i with rfl|rfl|⟨u,v⟩
    · exact .leaf h (o _ e y)
    · exact .leaf h (l _ e x)
    obtain ⟨a',b'⟩ := within e u v
    exact .split u v (s _ (TubeSlope.endpoints a').2) (l _ a' x) (o _ b' y)
  | join x y f g =>
    obtain ⟨l,r⟩ := within e (run_order x) (run_order y)
    exact .join (s _ (TubeSlope.endpoints l).2) (f l) (g r)

-- The gauge integral name itself does not mention Q.
def integral (R : Gauge) (X Y : Point) : Family :=
  fun n v => ∃ S, Run R (stage n) X Y S ∧ Tube (stage n) S v

def Divisions (R : Gauge) (X Y : Point) :=
  ∀ n, ∃ i, n≤i ∧ ∃ S, Run R (stage i) X Y S

theorem run_ready (r : Run R k X Y S) : Ready S := by
  induction r with
  | leaf => exact RealGrid.weight _ _ _
  | join _ _ l r =>
    exact ⟨PiecewiseMesh.supply.mpr ⟨l.1,r.1⟩,PiecewiseMesh.close l.2 r.2⟩

theorem supplied_iff : Supply (integral R X Y) ↔ Divisions R X Y := by
  constructor
  · intro s n
    obtain ⟨_,i,h,S,t,_⟩ := s n
    exact ⟨i,h,S,t⟩
  intro f n
  obtain ⟨i,h,S,t⟩ := f n
  obtain ⟨v,u⟩ := possible (run_ready t) (positive i)
  exact ⟨v,i,h,S,t,u⟩

theorem subfamily (z : ∀ n v, Late U n v → Late V n v)
    (f : Agree V W) : Agree U W := by
  constructor
  · intro k hk
    obtain ⟨i,g⟩ := f.1 k hk
    exact ⟨i,fun _ _ a b => g _ _ (z _ _ a) b⟩
  intro k hk
  obtain ⟨i,g⟩ := f.2 k hk
  exact ⟨i,fun _ _ a b => g _ _ a (z _ _ b)⟩

theorem recover (s : Present Q a b) (d : Sound Q R a b) (e : Span a b X Y)
    (w : Divisions R X Y) :
    Ready (integral R X Y) ∧ Ready (difference (Q Y) (Q X)) ∧
    Agree (integral R X Y) (difference (Q Y) (Q X)) ∧
    ∀ p, (Lower (integral R X Y) p ↔ Lower (difference (Q Y) (Q X)) p) ∧
         (Upper (integral R X Y) p ↔ Upper (difference (Q Y) (Q X)) p) := by
  have g : ∀ n v, Late (integral R X Y) n v → Late (certified Q X Y) n v := by
    rintro n v ⟨i,r,S,h,t⟩
    exact ⟨i,r,S,ledger s d (positive i) e h,t⟩
  have t := supplied_iff.mpr w
  have l : Supply (certified Q X Y) := by
    intro n
    obtain ⟨v,q⟩ := t n
    exact ⟨v,g n v q⟩
  obtain ⟨x,y⟩ := TubeSlope.endpoints e
  obtain ⟨_,v,a',_⟩ := recovery (supply_iff.mp l) (s _ x) (s _ y)
  have u := subfamily g a'
  exact ⟨⟨t,WeakAnchored.through v.1 u.1 u.2⟩,v,u,FixedSorted.both t v.1 u⟩

#print axioms tagged
#print axioms within
#print axioms ledger
#print axioms run_ready
#print axioms supplied_iff
#print axioms recover
end TubeDivision
