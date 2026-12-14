import TubeIntegral
set_option autoImplicit false
namespace TubeUniform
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

open TubeSlope (Recoding)

-- Only the completed graph is inspected. Continuity can even be restricted
-- to pairs where the second input is rational.
def AtSites (H : NameGraph) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ T Z x W,
    Exact H a b T Z → Exact H a b (rat x) W →
      Close m (guess T) (guess (rat x)) → Close k (guess Z) (guess W)

def sites (H : NameGraph) (a b : Value) : NameGraph :=
  fun x U => ∃ Z, Exact H a b (rat x) Z ∧ U = guess Z

def TotalGraph (H : NameGraph) (a b : Value) :=
  ∀ T, Inside a b T → ∃ Z, Exact H a b T Z

def UniformGraph (H : NameGraph) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ T Z X W,
    Exact H a b T Z → Exact H a b X W →
      Close m (guess T) (guess X) → Close k (guess Z) (guess W)

theorem site_total (s : TotalGraph H a b) : Domain (sites H a b) a b := by
  intro x p q ax xb px xq
  have i : Inside a b (rat x) :=
    ⟨fun r h => (show (rat r).U x from CutAudit.up (rat r).core ax h),
      fun r h => (show (rat r).L x from CutAudit.down (rat r).core xb h)⟩
  obtain ⟨Z,e⟩ := s _ i
  exact ⟨x,guess Z,ax,xb,px,xq,⟨Z,e,rfl⟩,RealGrid.supply Z⟩

theorem restrict_graph (h : UniformGraph H a b) : AtSites H a b := by
  intro k hk
  obtain ⟨m,hm,f⟩ := h k hk
  exact ⟨m,hm,fun T Z x W => f T Z (rat x) W⟩

private theorem twice (hk : 0<k) : 0<2*k := mulPos (positive 1) hk

private theorem nearby (hk : 0<k) (n : Near (2*(2*k)) x y) :
    Close k (guess (rat x)) (guess (rat y)) := by
  obtain ⟨i,l⟩ := (RealGrid.ready (rat x)).2 _ (twice hk)
  obtain ⟨j,r⟩ := (RealGrid.ready (rat y)).2 _ (twice (twice hk))
  refine ⟨i+j,?_⟩
  intro u v p q
  have f := lower_cutoff (Nat.le_add_right _ _) p
  have g := lower_cutoff (Nat.le_add_left _ _) q
  have a' := RealGrid.fixed x i
  have b' := RealGrid.fixed y j
  exact ⟨fun bad => (RelationalTail.split ((RelationalTail.split bad x).resolve_left (l _ _ a' f)) y).elim
    n.1 (r _ _ g b'),fun bad => (RelationalTail.split ((RelationalTail.split bad x).resolve_right
    (l _ _ f a')) y).elim (r _ _ b' g) n.2⟩

theorem site_uniform (h : AtSites H a b) : Uniform (sites H a b) a b := by
  intro k hk
  obtain ⟨m,hm,f⟩ := h _ hk
  refine ⟨_,twice (twice hm),?_⟩
  rintro x y U V _ _ _ _ ⟨⟨Z,e,rfl⟩,_⟩ ⟨⟨W,g,rfl⟩,_⟩ t
  exact f _ _ _ _ e g (nearby hm t)

-- A completed ordinate recovered from rational-site projections is a
-- genuine completed ordinate of the original graph, even without continuity.
theorem lift (e : Exact (sites H a b) a b T Z) : Exact H a b T Z := by
  intro k hk p q l r tp tq zl zr
  obtain ⟨m,hm,g⟩ := MetricChart.slack (RealGrid.supply Z) (RealGrid.lower zl) (RealGrid.upper zr)
  obtain ⟨c,d,y,z,f⟩ := MetricProbe.tight (RealGrid.supply Z) (RealGrid.ready Z).2 (twice hm)
  obtain ⟨x,v,_,_,⟨U,⟨⟨W,h,rfl⟩,_⟩,i,t⟩,px,xq,cv,vd⟩ := e _ (twice hm) p q c d tp tq
    ((RealGrid.tests Z c).1.mp y) ((RealGrid.tests Z d).2.mp z)
  obtain ⟨j,o⟩ := f (guess (rat v)) (RealGrid.lower cv) (RealGrid.upper vd)
  have close : Close m (guess Z) (guess W) := by
    refine ⟨j+i,?_⟩
    intro a b l r
    have u := o a v (lower_cutoff (Nat.le_add_right _ _) l) (RealGrid.fixed _ _)
    have v := t b (lower_cutoff (Nat.le_add_left _ _) r)
    exact ⟨fun bad => (RelationalTail.split bad _).elim u.1 v.1,
      fun bad => (RelationalTail.split bad _).elim v.2 u.2⟩
  obtain ⟨a',b'⟩ := g _ close
  exact h _ hk _ _ _ _ px xq ((RealGrid.tests W _).1.mp a') ((RealGrid.tests W _).2.mp b')


theorem project (ab : le a b) (s : Domain (sites H a b) a b) (h : AtSites H a b)
    (e : Exact H a b T Z) : Exact (sites H a b) a b T Z := by
  intro k hk p q l r tp tq zl zr
  have i := TubeFTC.inside (e _ hk)
  obtain ⟨j,hj,d⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tq)
  obtain ⟨u,hu,g⟩ := MetricChart.slack (RealGrid.supply Z) (RealGrid.lower zl) (RealGrid.upper zr)
  obtain ⟨m,hm,o⟩ := h _ hu
  have j' : j≤j+m := by have p := orderJoin (refl j) (weak hm);rw [Int.add_zero] at p;exact p
  have m' : m≤j+m := by have p := orderJoin (weak hj) (refl m);rw [comm 0,Int.add_zero] at p;exact p
  obtain ⟨c,d',a',b',f⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 (tri hj j')
  have tc := (RealGrid.tests T _).1.mp a'
  have td := (RealGrid.tests T _).2.mp b'
  obtain ⟨x,ax,xb,cx,xd,_⟩ := IntrinsicCharts.common ab T.core i.1 i.2 tc td tc td
  obtain ⟨y,_,ay,yb,cy,yd,⟨W,w,rfl⟩,sy⟩ := s x c d' ax xb cx xd
  have near := f (guess (rat y)) (RealGrid.lower cy) (RealGrid.upper yd)
  obtain ⟨py,yq⟩ := d _ (NamedContinuity.clip hj j' near)
  obtain ⟨wl,wr⟩ := g _ (o _ _ _ _ e w (NamedContinuity.clip hm m' near))
  have t : Accept (sites H a b) y (guess W) := ⟨⟨W,w,rfl⟩,sy⟩
  obtain ⟨V,E,G⟩ := TubeSlope.rational_site ay yb t (RealGrid.ready W).2
  obtain ⟨vl,vr⟩ := G _ _ wl wr
  exact E _ hk _ _ _ _ ((RealGrid.tests _ _).1.mp py) ((RealGrid.tests _ _).2.mp yq) vl vr

theorem recoding (ab : le a b) (s : Domain (sites H a b) a b) (h : AtSites H a b) :
    Recoding H (sites H a b) a b := fun _ _ => ⟨project ab s h,lift⟩

#print axioms site_total
#print axioms restrict_graph
#print axioms site_uniform
#print axioms lift
#print axioms project
#print axioms recoding
end TubeUniform
