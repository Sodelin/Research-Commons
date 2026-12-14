import TubeRecode
set_option autoImplicit false
namespace TubeSlope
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

open TubeFTC (Accept Exact)
variable {K : NameGraph}

-- Directed approximation at rational input sites. The new site need
-- not be the same, and the family and site may vary with the precision.
def Shadows (H K : NameGraph) (a b : Value) :=
  ∀ x U, le a x → le x b → Accept H x U →
    ∀ p q, lt p x → lt x q → ∀ k : Int, 0<k →
      ∃ y V, le a y ∧ le y b ∧ lt p y ∧ lt y q ∧ Accept K y V ∧ Close k V U

def Stable (H : NameGraph) (a b : Value) :=
  ∀ x U, le a x → le x b → Accept H x U → Cauchy U

theorem carries (h : Shadows H K a b) (e : Exact H a b X Y) : Exact K a b X Y := by
  intro k hk p q l r px xq yl yr
  have t := mulPos (positive 1) hk
  obtain ⟨x,v,ax,xb,⟨U,d,g⟩,px',xq',lv,vr⟩ := e _ t _ _ _ _ px xq yl yr
  obtain ⟨y,V,ay,yb,py,yq,c,z⟩ := h _ _ ax xb d p q px' xq' _ t
  exact ⟨y,v,ay,yb,⟨V,c,TubeFTC.move hk (refl _) z d.2 g⟩,py,yq,lv,vr⟩

theorem rational_site (ax : le a x) (xb : le x b) (d : Accept H x U) (c : Cauchy U) :
    ∃ Z : Point, Exact H a b (rat x) Z ∧ ∀ l r, Lower U l → Upper U r → Z.L l ∧ Z.U r := by
  obtain ⟨l,r⟩ := CleanCut.inhabited d.2 c
  let Z : Point := ⟨Lower U,Upper U,MetricChart.core d.2 c,l,r⟩
  refine ⟨Z,?_,fun _ _ p q => ⟨p,q⟩⟩
  rintro k hk p q l r px xq ⟨i,hi,m,f⟩ ⟨j,hj,n,g⟩
  obtain ⟨o,u⟩ := c k hk
  obtain ⟨v,z⟩ := d.2 (m+n+o)
  have L := Nat.le_trans (Nat.le_add_right m n) (Nat.le_add_right (m+n) o)
  have R := Nat.le_trans (Nat.le_add_left n m) (Nat.le_add_right (m+n) o)
  have y := lower_cutoff (Nat.le_add_left _ _) z
  exact ⟨x,v,ax,xb,⟨U,d,o,fun w h => ⟨u _ _ h y,u _ _ y h⟩⟩,px,xq,
    RelationalTail.pos hi (f v (lower_cutoff L z)),RelationalTail.pos hj (g v (lower_cutoff R z))⟩

theorem detect (s : Stable H a b) (h : ∀ X Y, Exact H a b X Y → Exact K a b X Y) :
    Shadows H K a b := by
  intro x U ax xb d p q px xq k hk
  have c := s x U ax xb d
  obtain ⟨Z,t,f⟩ := rational_site ax xb d c
  have j := mulPos (positive 1) hk
  obtain ⟨l,r,lo,hi,i⟩ := MetricProbe.tight d.2 c j
  obtain ⟨zl,zr⟩ := f l r lo hi
  obtain ⟨y,v,ay,yb,⟨V,g,m,b⟩,py,yq,lv,vr⟩ := h _ _ t _ j _ _ _ _ px xq zl zr
  obtain ⟨n,z⟩ := i (guess (rat v)) (RealGrid.lower lv) (RealGrid.upper vr)
  refine ⟨y,V,ay,yb,py,yq,g,n+m,?_⟩
  intro w u hw hu
  have r := b w (lower_cutoff (Nat.le_add_left _ _) hw)
  have e := z u v (lower_cutoff (Nat.le_add_right _ _) hu) (RealGrid.fixed v _)
  exact ⟨fun bad => (RelationalTail.split bad v).elim r.2 e.2,
    fun bad => (RelationalTail.split bad v).elim e.1 r.1⟩

theorem graph_iff (s : Stable H a b) (t : Stable K a b) :
    Recoding H K a b ↔ Shadows H K a b ∧ Shadows K H a b :=
  ⟨fun e => ⟨detect s (fun _ _ => (e _ _).mp),detect t (fun _ _ => (e _ _).mpr)⟩,
   fun e _ _ => ⟨carries e.1,carries e.2⟩⟩

theorem raw (s : Shadows H K a b) (t : Shadows K H a b)
    (l : CutHost.Same X A) (r : CutHost.Same Y B) :
    oriented H a b X Y n v ↔ oriented K a b A B n v :=
  recode (fun _ _ => ⟨carries s,carries t⟩) l r

#print axioms carries
#print axioms rational_site
#print axioms detect
#print axioms graph_iff
#print axioms raw
end TubeSlope
