import TubeDivision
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

open RationalProgram.Fixed (index optimal interior)

def certified (Q : Field) (X Y : Point) : Family :=
  fun n v => ∃ S, Ledger Q (stage n) X Y S ∧ Tube (stage n) S v

def Available (Q : Field) (X Y : Point) :=
  ∀ n, ∃ i, n≤i ∧ ∃ S, Ledger Q (stage i) X Y S

theorem possible (r : Ready S) (hk : 0<k) : ∃ v, Tube k S v := by
  obtain ⟨i,f⟩ := r.2 k hk
  obtain ⟨v,h⟩ := r.1 i
  exact ⟨v,i,fun w e => ⟨f w v e h,f v w h e⟩⟩

theorem supply_iff : Supply (certified Q X Y) ↔ Available Q X Y := by
  constructor
  · intro s n
    obtain ⟨_,i,h,S,t,_⟩ := s n
    exact ⟨i,h,S,t⟩
  intro f n
  obtain ⟨i,h,S,t⟩ := f n
  obtain ⟨v,u⟩ := possible (ready t) (positive i)
  exact ⟨v,i,h,S,t,u⟩

private theorem chain (p : Near (2*k) x y) (q : Near (2*k) y z) : Near k x z :=
  ⟨fun h => (RelationalTail.split h y).elim p.1 q.1,
    fun h => (RelationalTail.split h y).elim q.2 p.2⟩

theorem approach (h : Ledger Q (stage n) X Y S) (g : Tube (stage n) S v)
    (p : X.L a) (q : Y.U b) (hk : 0<k) (f : 2*k ≤ stage n)
    (e : (2*k)*delta b a < stage n*(a.d*b.d)) :
    Tube k (difference (Q Y) (Q X)) v := by
  obtain ⟨i,l⟩ := g
  obtain ⟨m,t⟩ := telescope h (positive n) i
  obtain ⟨j,u⟩ := RealGrid.left p
  obtain ⟨r,z⟩ := RealGrid.right q
  obtain ⟨x,hx⟩ := RealGrid.supply X (j+m)
  obtain ⟨y,hy⟩ := RealGrid.supply Y (r+m)
  have dk := mulPos (positive 1) hk
  have width := interior dk (weak (u _ (lower_cutoff (Nat.le_add_right _ _) hx)))
    (weak (z _ (lower_cutoff (Nat.le_add_right _ _) hy))) e
  rw [timesComm x.d y.d] at width
  refine ⟨m,?_⟩
  intro w a'
  obtain ⟨b,a,r,l',rfl⟩ := PrimitiveIncrement.late.mp a'
  obtain ⟨s,h',o⟩ := t x y a b (lower_cutoff (Nat.le_add_left _ _) hx)
    (lower_cutoff (Nat.le_add_left _ _) hy) l' r
  exact chain (RationalProgram.clip dk f (l _ h'))
    ⟨GaugeLedger.small dk (positive n) width o.1,GaugeLedger.small dk (positive n) width o.2⟩

theorem ordered (h : Ledger Q k X Y S) : less X Y := by
  induction h with
  | leaf z _ => exact z
  | split l r => exact CutHost.trans l r
  | join _ _ _ l r => exact CutHost.trans l r

theorem accuracy (w : Available Q X Y) (hk : 0<k) :
    ∃ n, ∀ v, Late (certified Q X Y) n v → Tube k (difference (Q Y) (Q X)) v := by
  obtain ⟨a,p⟩ := X.left
  obtain ⟨b,q⟩ := Y.right
  obtain ⟨_,_,_,t⟩ := w 0
  obtain ⟨x,l,r⟩ := ordered t
  have ab := TubePatch.smaller (CutAudit.separated X.core p l)
    (weak (CutAudit.separated Y.core r q))
  have dk := mulPos (SignedOrderCore.positive 1) hk
  obtain ⟨j,f⟩ := oneRep dk
  let i := index a b (2*k)
  have g := (optimal ab dk).1.2
  refine ⟨i+j,?_⟩
  rintro v ⟨n,u,S,o,h⟩
  have z := stageLe (Nat.le_trans (Nat.le_add_right _ _) u)
  exact approach o h p q hk (f.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) u))
    (tri g (rightScale (mulPos a.pos b.pos) z))

theorem settle (w : Available Q X Y) :
    Cauchy (difference (Q Y) (Q X)) := by
  intro k hk
  obtain ⟨n,g⟩ := accuracy w (mulPos (SignedOrderCore.positive 1) hk)
  obtain ⟨v,t⟩ := supply_iff.mpr w n
  obtain ⟨i,e⟩ := g _ t
  exact ⟨i,fun _ _ p q bad => (RelationalTail.split bad v).elim (e _ q).2 (e _ p).1⟩

theorem recovery (w : Available Q X Y) (x : Supply (Q X)) (y : Supply (Q Y)) :
    Ready (certified Q X Y) ∧ Ready (difference (Q Y) (Q X)) ∧
    Agree (certified Q X Y) (difference (Q Y) (Q X)) ∧
    ∀ p, (Lower (certified Q X Y) p ↔ Lower (difference (Q Y) (Q X)) p) ∧
         (Upper (certified Q X Y) p ↔ Upper (difference (Q Y) (Q X)) p) := by
  have a' := supply_iff.mpr w
  have b' := PrimitiveIncrement.supply y x
  have c := settle w
  have h (k : Int) (hk : 0<k) :
      Close k (certified Q X Y) (difference (Q Y) (Q X)) := by
    have j := mulPos (SignedOrderCore.positive 1) hk
    obtain ⟨n,f⟩ := accuracy w j
    obtain ⟨i,g⟩ := c _ j
    refine ⟨n+i,?_⟩
    intro u v l r
    obtain ⟨m,t⟩ := f _ (lower_cutoff (Nat.le_add_right _ _) l)
    obtain ⟨z,o⟩ := b' (m+i)
    have q := lower_cutoff (Nat.le_add_left _ _) o
    have p := lower_cutoff (Nat.le_add_left _ _) r
    exact chain (t _ (lower_cutoff (Nat.le_add_right _ _) o)) ⟨g _ _ p q,g _ _ q p⟩
  have e : Agree (certified Q X Y) (difference (Q Y) (Q X)) := by
    constructor <;> intro k hk <;> obtain ⟨n,t⟩ := h k hk
    · exact ⟨n,fun _ _ p q => (t _ _ p q).2⟩
    exact ⟨n,fun _ _ p q => (t _ _ q p).1⟩
  exact ⟨⟨a',WeakAnchored.through b' e.1 e.2⟩,⟨b',c⟩,e,FixedSorted.both a' b' e⟩

#print axioms possible
#print axioms supply_iff
#print axioms approach
#print axioms accuracy
#print axioms settle
#print axioms recovery
end TubeDivision
