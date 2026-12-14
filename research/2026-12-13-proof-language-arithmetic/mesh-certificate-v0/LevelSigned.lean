import LevelPoint
import SignedQuotient
set_option autoImplicit false
namespace LevelSigned
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Late)
open SignedOrderCore PairArithmetic
open NamedGraph (constant Agree)
open WindowSlope (le)
open CutAudit (lt Core)
open ReverseLocal (atPoint)
open MetricChart (Close)
open CenterTilt (Bracket supplied middle edge)
open AnchoredMean (Up)
open ReadingLevels (rows)
variable {a b x : Value} {X M Y : Family} {P F : Value → Family}

-- Ordinary epsilon-delta continuity using a whole approximating family
-- at each rational input. The cutoff for a fixed ordinate may vary with x.
def Continuous (F : Value → Family) (a b : Value) (X Y : Family) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ x, le a x → le x b →
    Close m X (constant x) → Close k Y (atPoint F x)

theorem criterion (sx : Supply X) (cx : Cauchy X) (sy : Supply Y) (cy : Cauchy Y) :
    Continuous F a b X Y ↔
      LevelPoint.Trap F a b (Lower X) (Upper X) (Lower Y) (Upper Y) := by
  constructor
  · intro h l u vl wu
    obtain ⟨k,hk,f⟩ := MetricChart.slack sy vl wu
    obtain ⟨m,hm,g⟩ := h k hk
    obtain ⟨p,q,lp,uq,w⟩ := MetricChart.chart sx cx hm
    exact ⟨p,q,lp,uq,fun x i j r t => f _ (g x i j (w x (weak r) (weak t)))⟩
  intro h k hk
  obtain ⟨l,u,vl,wu,w⟩ := MetricProbe.tight sy cy hk
  obtain ⟨p,q,lp,uq,g⟩ := h l u vl wu
  obtain ⟨m,hm,f⟩ := MetricChart.inside sx lp uq
  refine ⟨m,hm,?_⟩
  intro x ax xb near
  obtain ⟨px,xq⟩ := f x near
  obtain ⟨ly,yu⟩ := g _ ax xb px xq
  exact w _ ly yu

def Derivative (P F : Value → Family) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ X M Y, Supply X ∧ Cauchy X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      Supply M ∧ Cauchy M ∧ Supply Y ∧ Cauchy Y ∧ Continuous F a b X Y ∧
      (∀ x, le a x → le x b → Agree (constant x) X → Agree (atPoint P x) M) ∧
      SignedQuotient.Limit P a b X M Y

private theorem fixed (x : Value) : Supply (constant x) ∧ Cauchy (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_⟩
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,e⟩ ⟨_,_,d⟩ h
  change y=x at e
  change z=x at d
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)

-- The coincidence guard forces consistency of primitive values,
-- while continuity including the center forces consistency of ordinates.
theorem coherent (h : Derivative P F a b) (ax : le a x) (xb : le x b) :
    Cauchy (atPoint P x) ∧ Cauchy (atPoint F x) := by
  obtain ⟨L,U,q,lo,hi⟩ := PointCoherence.rational x
  have left (t : Value) (e : lt t a) : L t := by
    apply (lo t).mpr
    have z := ltScale x.pos e
    have w := scale t.pos ax
    apply ltUnscale a.pos
    simp only [slide,timesComm,switch] at z w ⊢
    exact tri z w
  have right (t : Value) (e : lt b t) : U t := by
    apply (hi t).mpr
    have z := ltScale x.pos e
    have w := scale t.pos xb
    apply ltUnscale b.pos
    simp only [slide,timesComm,switch] at z w ⊢
    exact weakStrict w z
  obtain ⟨X,M,Y,sx,cx,e,sm,_,sy,_,t,eq,_⟩ := h L U q left right
  obtain ⟨s,c⟩ := fixed x
  have f := RationalAnchor.strict (F:=constant x) (q:=x)
    (fun n => ⟨x,⟨n,Nat.le_refl _,rfl⟩,rfl⟩) c
  have same : Agree (constant x) X := (RelationalTail.same_iff s sx c cx).mpr
    (fun r => (f r).1.trans ((lo r).symm.trans (e r).1.symm))
  have g := eq x ax xb same
  refine ⟨WeakAnchored.through sm g.1 g.2,?_⟩
  intro k hk
  obtain ⟨m,hm,w⟩ := t _ (mulPos (positive 1) hk)
  obtain ⟨i,o⟩ := same.1 m hm
  obtain ⟨j,r⟩ := same.2 m hm
  have near : Close m X (constant x) := by
    refine ⟨i+j,?_⟩
    intro u v a' b'
    exact ⟨o _ _ (RelationalTail.lower_cutoff (Nat.le_add_right _ _) b')
      (RelationalTail.lower_cutoff (Nat.le_add_right _ _) a'),
      r _ _ (RelationalTail.lower_cutoff (Nat.le_add_left _ _) a')
      (RelationalTail.lower_cutoff (Nat.le_add_left _ _) b')⟩
  obtain ⟨n,d⟩ := w x ax xb near
  obtain ⟨z,e'⟩ := sy n
  exact ⟨n,fun u v a' b' bad => (d z u e' a').1
    ((RelationalTail.split bad z).resolve_left (d z v e' b').2)⟩

#print axioms criterion
#print axioms coherent

private theorem bottom (h : Up (constant x) X) : Lower X x := by
  obtain ⟨k,hk,n,t⟩ := h
  exact ⟨k,hk,n,fun y g => t x y ⟨n,Nat.le_refl _,rfl⟩ g⟩

private theorem top (h : Up X (constant x)) : Upper X x := by
  obtain ⟨k,hk,n,t⟩ := h
  exact ⟨k,hk,n,fun y g => t y x g ⟨n,Nat.le_refl _,rfl⟩⟩

-- Keep the same Y from continuity and the pointwise quotient limit
-- through all comparisons. No choice of a global completed function.
theorem pointwise (h : Derivative P F a b) (s : EndpointTest.Supplied P a b) :
    LevelPoint.Pointwise P F a b := by
  intro L U core lo hi
  obtain ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,t,eq,d⟩ := h L U core lo hi
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := CleanCut.inhabited sy cy
  have limit := (SignedQuotient.criterion sx cx (fun z p => (e z).1.mpr (lo z p))
    (fun z p => (e z).2.mpr (hi z p))).mp d
  have probe := (MetricProbe.criterion sx cx sy cy).mp limit
  have brackets (l u : Value) (vl : Lower Y l) (wu : Upper Y u) :
      ∃ p q, L p ∧ U q ∧
        (∀ x, le a x → lt p x → ¬U x →
          Bracket False (constant x) (atPoint P x) X M l u) ∧
        (∀ y, le y b → lt y q → ¬L y →
          Bracket False X M (constant y) (atPoint P y) l u) := by
    obtain ⟨p,q,lp,uq,A,B⟩ := probe l u vl wu
    refine ⟨p,q,(e p).1.mp lp,(e q).2.mp uq,?_,?_⟩
    · intro x ax px nx
      have xb : le x b := order (fun bad => nx (hi _ bad))
      obtain ⟨sr,cr⟩ := fixed x
      have sf := s x ax xb
      exact PositiveComparison.compare sr sx sf sm cr cx (coherent h ax xb).1 cm
        (PositiveComparison.closed cr cx (fun z => nx ((e x).2.mp (top z)))) (eq x ax xb)
        (fun z => PrimitiveRate.hits (PrimitiveRate.supply sr sf sx sm z)
          (A x ax px (bottom z)).1 (A x ax px (bottom z)).2)
    intro y yb yq ny
    have ay : le a y := order (fun bad => ny (lo _ bad))
    obtain ⟨sr,cr⟩ := fixed y
    have sf := s y ay yb
    have symm {R T : Family} (r : Agree R T) : Agree T R := ⟨r.2,r.1⟩
    exact PositiveComparison.compare sx sr sm sf cx cr cm (coherent h ay yb).1
      (PositiveComparison.closed cx cr (fun z => ny ((e y).1.mp (bottom z))))
      (fun r => symm (eq y ay yb (symm r)))
      (fun z => PrimitiveRate.hits (PrimitiveRate.supply sx sm sr sf z)
        (B y yb yq (top z)).1 (B y yb yq (top z)).2)
  refine ⟨Lower Y,Upper Y,MetricChart.core sy cy,⟨v,hv⟩,⟨w,hw⟩,?_,?_,?_⟩
  · intro l u vl wu
    obtain ⟨p,q,lp,uq,g⟩ := (criterion sx cx sy cy).mp t l u vl wu
    exact ⟨p,q,(e p).1.mp lp,(e q).2.mp uq,g⟩
  · intro l vl
    obtain ⟨p,q,f,g,A,B⟩ := brackets l w vl hw
    exact ⟨p,q,_,f,g,supplied sx sm l,
      fun x ax px nx => (CenterTilt.lower (A x ax px nx) (edge P x l) (middle X M l)).1,
      fun y yb yq ny => (CenterTilt.lower (B y yb yq ny) (middle X M l) (edge P y l)).1⟩
  intro u wu
  obtain ⟨p,q,f,g,A,B⟩ := brackets v u hv wu
  exact ⟨p,q,_,f,g,OrientedCut.supply (supplied sx sm u),
    fun x ax px nx => (CenterTilt.upper (A x ax px nx) (edge P x u) (middle X M u)).1,
    fun y yb yq ny => (CenterTilt.upper (B y yb yq ny) (middle X M u) (edge P y u)).1⟩

theorem valid (h : Derivative P F a b) (t : EndpointTest.Supplied F a b) :
    ReadingLevels.Valid F a b :=
  fun x i => ⟨t x i.1 i.2,(coherent h i.1 i.2).2⟩

theorem reverse (ab : lt a b) (bar : GaugeBar.Bar a b)
    (s : EndpointTest.Supplied P a b) (t : EndpointTest.Supplied F a b)
    (h : Derivative P F a b) :
    Supply (rows F a b) ∧ Cauchy (rows F a b) ∧ CutShape.IsCut (rows F a b) ∧
    ∀ p, (Lower (rows F a b) p ↔ Lower (GaugeWindow.increment P a b) p) ∧
      (Upper (rows F a b) p ↔ Upper (GaugeWindow.increment P a b) p) :=
  LevelPoint.reverse ab bar (valid h t) s (pointwise h s)

#print axioms pointwise
#print axioms valid
#print axioms reverse
end LevelSigned
