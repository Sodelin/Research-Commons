import TubeFTCOne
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

open TubeSlope (slope rate secant)
abbrev Field := Point → Point → Prop
variable {F : Field}

def samples (F : Field) : NameGraph :=
  fun x U => ∃ Z, F (rat x) Z ∧ U = guess Z

def Defined (F : Field) (a b : Value) :=
  ∀ X, Inside a b X → ∃ Z, F X Z

def AgainstSites (F : Field) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ T Z y W,
    Inside a b T → le a y → le y b → F T Z → F (rat y) W →
      Close m (guess T) (guess (rat y)) → Close k (guess Z) (guess W)

private theorem inside_rat (ax : le a x) (xb : le x b) : Inside a b (rat x) :=
  ⟨fun r h => (show (rat r).U x from CutAudit.up (rat r).core ax h),
   fun r h => (show (rat r).L x from CutAudit.down (rat r).core xb h)⟩

theorem support (s : Defined F a b) : Domain (samples F) a b := by
  intro x p q ax xb px xq
  obtain ⟨Z,e⟩ := s _ (inside_rat ax xb)
  exact ⟨x,guess Z,ax,xb,px,xq,⟨Z,e,rfl⟩,RealGrid.supply Z⟩

private theorem twiceR (hk : 0<k) : 0<2*k := mulPos (positive 1) hk

private theorem rnear (hk : 0<k) (n : Near (2*(2*k)) x y) :
    Close k (guess (rat x)) (guess (rat y)) := by
  obtain ⟨i,l⟩ := (RealGrid.ready (rat x)).2 _ (twiceR hk)
  obtain ⟨j,r⟩ := (RealGrid.ready (rat y)).2 _ (twiceR (twiceR hk))
  refine ⟨i+j,?_⟩
  intro u v p q
  have f := lower_cutoff (Nat.le_add_right _ _) p
  have g := lower_cutoff (Nat.le_add_left _ _) q
  have a' := RealGrid.fixed x i
  have b' := RealGrid.fixed y j
  exact ⟨fun bad => (RelationalTail.split ((RelationalTail.split bad x).resolve_left (l _ _ a' f)) y).elim
    n.1 (r _ _ g b'),fun bad => (RelationalTail.split ((RelationalTail.split bad x).resolve_right
    (l _ _ f a')) y).elim (r _ _ b' g) n.2⟩


theorem input_uniform (h : AgainstSites F a b) : Uniform (samples F) a b := by
  intro k hk
  obtain ⟨m,hm,f⟩ := h _ hk
  refine ⟨_,twiceR (twiceR hm),?_⟩
  rintro x y U V ax xb ay yb ⟨⟨Z,e,rfl⟩,_⟩ ⟨⟨W,g,rfl⟩,_⟩ t
  exact f _ _ _ _ (inside_rat ax xb) ay yb e g (rnear hm t)

theorem include_value (ab : le a b) (s : Domain (samples F) a b) (h : AgainstSites F a b)
    (i : Inside a b T) (e : F T Z) : Exact (samples F) a b T Z := by
  intro k hk p q l r tp tq zl zr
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
  obtain ⟨wl,wr⟩ := g _ (o _ _ _ _ i ay yb e w (NamedContinuity.clip hm m' near))
  have t : Accept (samples F) y (guess W) := ⟨⟨W,w,rfl⟩,sy⟩
  obtain ⟨V,E,G⟩ := TubeSlope.rational_site ay yb t (RealGrid.ready W).2
  obtain ⟨vl,vr⟩ := G _ _ wl wr
  exact E _ hk _ _ _ _ ((RealGrid.tests _ _).1.mp py) ((RealGrid.tests _ _).2.mp yq) vl vr


private theorem keep {F : Family} (g : CutHost.Same T Z) (h : Close k (guess T) F) :
    Close k (guess Z) F := by
  obtain ⟨n,f⟩ := h
  refine ⟨n,?_⟩
  rintro x y ⟨j,r,l,u,a,b,c,d,e⟩ t
  exact f x y ⟨j,r,l,u,(g _).1.mpr a,(g _).2.mpr b,c,d,e⟩ t

-- Directly supplied as a relation on completed points, not a graph
-- closure, evaluator, primitive, or pre-existing integral.
theorem field_ftc (ab : lt a b) (s : Defined F a b) (h : AgainstSites F a b) :
    Ready (solid (samples F) a b (rat a) (rat b)) ∧
    ∀ T Z, Inside a b T → F T Z →
    Exact (samples F) a b T Z ∧
    (∀ W, Exact (samples F) a b T W → CutHost.Same Z W) ∧
    ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, Span a b X Y →
      Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      Close k (guess Z) (rate (samples F) a b X Y) ∧
      Close k (guess Z) (slope (samples F) a b X Y) ∧ Close k (guess Z) (slope (samples F) a b Y X) ∧
      ∀ A, Span a b A X → Close k (guess Z) (secant (samples F) a b A X Y) := by
  have d := support s
  have u := input_uniform h
  obtain ⟨w,f⟩ := forward ab (layers d u) (fine u)
  refine ⟨w,?_⟩
  intro T Z i e
  obtain ⟨Y,_,g,r⟩ := f _ i
  have t := include_value (weak ab) d h i e
  have z := g _ t
  refine ⟨t,fun W p q => ⟨(z q).1.symm.trans ((g W p) q).1,
    (z q).2.symm.trans ((g W p) q).2⟩,?_⟩
  intro k hk
  obtain ⟨m,hm,b⟩ := r k hk
  refine ⟨m,hm,?_⟩
  intro X Y p x y
  obtain ⟨i,j,l,o⟩ := b X Y p x y
  exact ⟨keep z i,keep z j,keep z l,fun _ a => keep z (o _ a)⟩

#print axioms support
#print axioms input_uniform
#print axioms include_value
#print axioms field_ftc
end TubeUniform
