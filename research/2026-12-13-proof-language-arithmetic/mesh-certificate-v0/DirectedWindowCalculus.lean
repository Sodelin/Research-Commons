import ZeroLengthWindow
set_option autoImplicit false
namespace DirectedWindowCalculus
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open NamedGraph (Agree constant)
open PrimitiveIncrement (difference)
open BoundaryPrefixAnchor (Placement initial)
open CalibrationCharacterization (Ready)
open OrdinaryFreeSeam (Integrates)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg reverse)
open AdjacentSplice (Same)
open PiecewiseMesh (pair assemble)
variable {a b : Value} {G : Graph} {O X Y Z : Point}

inductive Orientation (a b : Value) (X Y : Point) : Type
  | forward : Span a b X Y → Orientation a b X Y
  | equal : CutHost.Same X Y → Orientation a b X Y
  | backward : Span a b Y X → Orientation a b X Y

def directed (G : Graph) (e : Orientation a b X Y) : Family :=
  match e with
  | .forward _ => readings G a b X Y
  | .equal _ => constant (atom 0)
  | .backward _ => reverse (readings G a b Y X)

def flip (e : Orientation a b X Y) : Orientation a b Y X :=
  match e with
  | .forward s => .backward s
  | .equal e => .equal (fun q=>⟨(e q).1.symm,(e q).2.symm⟩)
  | .backward s => .forward s

def increment (G : Graph) (p : Placement a b O X) (q : Placement a b O Y) : Family :=
  difference (initial G q) (initial G p)

private theorem dr {F G : Family} (f : Ready F) (g : Ready G) : Ready (difference F G) :=
  ⟨PrimitiveIncrement.supply f.1 g.1,PrimitiveIncrement.below f.2 g.2⟩

private theorem sound {F C : Family} (s : Ready F) (t : Ready C)
    (l : ∀ n, ∃ x y,Late F n x ∧ Late C n y ∧ Same x y) : Agree F C :=
  (RelationalTail.same_iff s.1 t.1 s.2 t.2).mpr (JoinAudit.exact_enough s.1 t.1 s.2 t.2 l)

private theorem mirror {F : Family} (s : Ready F) : Ready (reverse F) :=
  ⟨OrientedCut.supply s.1,OrientedCut.cauchy s.2⟩

private theorem mirror_agree {F H : Family} (e : Agree F H) : Agree (reverse F) (reverse H) := by
  have work {L R : Family} (x : RelationalTail.Below L R) :
      RelationalTail.Below (reverse R) (reverse L) := by
    intro j hj
    obtain ⟨n,t⟩ := x j hj
    refine ⟨n,?_⟩
    intro u v a b q
    obtain ⟨y,r,rfl⟩ := OrientedCut.late.mp a
    obtain ⟨z,s,rfl⟩ := OrientedCut.late.mp b
    exact t z y s r (OrientedCut.reflected.mp q)
  exact ⟨work e.2,work e.1⟩

theorem antisymmetric_names {F H : Family} (f : Ready F) (h : Ready H) :
    Agree (difference F H) (reverse (difference H F)) := by
  apply sound (dr f h) (mirror (dr h f))
  intro n
  obtain ⟨x,p⟩ := f.1 n
  obtain ⟨y,q⟩ := h.1 n
  refine ⟨_,_,PrimitiveIncrement.late.mpr ⟨x,y,p,q,rfl⟩,
    OrientedCut.late.mpr ⟨_,PrimitiveIncrement.late.mpr ⟨y,x,q,p,rfl⟩,rfl⟩,?_⟩
  rw [Spike.Stack.negative,OrientedCut.involution,Spike.Stack.symV x (neg y)]
  exact rfl

private theorem prefix_recode (g : Integrates G a b) (p : Placement a b O X)
    (e : CutHost.Same X Y) :
    Agree (initial G p) (initial G (ZeroLengthWindow.recode p (fun _=>⟨Iff.rfl,Iff.rfl⟩) e)) :=
  ZeroLengthWindow.recode_exact g p (fun _=>⟨Iff.rfl,Iff.rfl⟩) e

private theorem same_placement (g : Integrates G a b) (p q : Placement a b O X) :
    Agree (initial G p) (initial G q) := by
  have disjoint (e : CutHost.Same O X) (s : Span a b O X) : False := by
    obtain ⟨z,l,u⟩ := s.2.1
    exact X.core.apart z u ((e z).2.mp l)
  cases p with
  | coincident e =>
    cases q with
    | coincident f => exact ZeroLengthWindow.collapsed_exact e
    | earlier f => exact False.elim (disjoint e f)
  | earlier e =>
    cases q with
    | coincident f => exact False.elim (disjoint f e)
    | earlier f =>
      have r := (BoundaryPrefixAnchor.start_ready g (Placement.earlier e)).2
      exact ⟨r,r⟩

theorem reads (g : Integrates G a b) (p : Placement a b O X) (q : Placement a b O Y)
    (e : Orientation a b X Y) : Agree (increment G p q) (directed G e) := by
  cases e with
  | forward s =>
    let r := ZeroLengthWindow.compose p (Placement.earlier s)
    have a := BoundaryPrefixAnchor.start_ready g p
    have b := BoundaryPrefixAnchor.start_ready g r
    exact NamedGraph.trans (dr b a).1
      (PrimitiveIncrement.congr (same_placement g q r) ⟨a.2,a.2⟩)
      (ZeroLengthWindow.subtract g p (Placement.earlier s))
  | equal s =>
    let r := ZeroLengthWindow.recode p (fun _=>⟨Iff.rfl,Iff.rfl⟩) s
    have a := BoundaryPrefixAnchor.start_ready g p
    have b := BoundaryPrefixAnchor.start_ready g r
    have e := prefix_recode g p s
    exact NamedGraph.trans (dr a a).1
      (PrimitiveIncrement.congr
        (NamedGraph.trans b.1 (same_placement g q r) ⟨e.2,e.1⟩) ⟨a.2,a.2⟩) (CalibrationCharacterization.self_zero a)
  | backward s =>
    let r := ZeroLengthWindow.compose q (Placement.earlier s)
    have a := BoundaryPrefixAnchor.start_ready g p
    have b := BoundaryPrefixAnchor.start_ready g q
    have c := BoundaryPrefixAnchor.start_ready g r
    have f := NamedGraph.trans (dr c b).1
      (PrimitiveIncrement.congr (same_placement g p r) ⟨b.2,b.2⟩)
      (ZeroLengthWindow.subtract g q (Placement.earlier s))
    exact NamedGraph.trans (mirror (dr a b)).1 (antisymmetric_names b a) (mirror_agree f)

theorem cocycle_names {A B C : Family} (a : Ready A) (b : Ready B) (c : Ready C) :
    Agree (pair (difference B A) (difference C B)) (difference C A) := by
  have l := dr b a
  have r := dr c b
  apply sound ⟨PiecewiseMesh.supply.mpr ⟨l.1,r.1⟩,PiecewiseMesh.close l.2 r.2⟩ (dr c a)
  intro n
  obtain ⟨x,hx⟩ := a.1 n
  obtain ⟨y,hy⟩ := b.1 n
  obtain ⟨z,hz⟩ := c.1 n
  refine ⟨_,_,assemble (PrimitiveIncrement.late.mpr ⟨y,x,hy,hx,rfl⟩)
    (PrimitiveIncrement.late.mpr ⟨z,y,hz,hy,rfl⟩),
    PrimitiveIncrement.late.mpr ⟨z,x,hz,hx,rfl⟩,?_⟩
  rw [Spike.Stack.exchange y (neg x) z (neg y),Spike.Stack.symV (neg x) (neg y),←Spike.Stack.assoc]
  exact GaugeReplay.carryAdd (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel y z) rfl

theorem cocycle (g : Integrates G a b) (p : Placement a b O X) (q : Placement a b O Y)
    (r : Placement a b O Z) :
    Agree (pair (increment G p q) (increment G q r)) (increment G p r) :=
  cocycle_names (BoundaryPrefixAnchor.start_ready g p) (BoundaryPrefixAnchor.start_ready g q)
    (BoundaryPrefixAnchor.start_ready g r)


theorem directed_ready (g : Integrates G a b) (e : Orientation a b X Y) :
    Ready (directed G e) := by
  cases e with
  | forward s => exact BoundaryPrefixAnchor.start_ready g (Placement.earlier s)
  | equal s => exact BoundaryPrefixAnchor.start_ready g (Placement.coincident (a:=a) (b:=b) s)
  | backward s => exact mirror (BoundaryPrefixAnchor.start_ready g (Placement.earlier s))

theorem antisymmetric (g : Integrates G a b) (p : Placement a b O X) (q : Placement a b O Y)
    (e : Orientation a b X Y) :
    Agree (directed G (flip e)) (reverse (directed G e)) := by
  have f := reads g p q e
  have r := reads g q p (flip e)
  have px := BoundaryPrefixAnchor.start_ready g p
  have py := BoundaryPrefixAnchor.start_ready g q
  exact NamedGraph.trans (dr px py).1 ⟨r.2,r.1⟩
    (NamedGraph.trans (mirror (dr py px)).1 (antisymmetric_names px py) (mirror_agree f))

theorem pair_agree {A B C D : Family} (p : Agree A B) (q : Agree C D) :
    Agree (pair A C) (pair B D) :=
  ⟨TiledRateBudget.pair_below p.1 q.1,TiledRateBudget.pair_below p.2 q.2⟩

theorem directed_cocycle (g : Integrates G a b)
    (p : Placement a b O X) (q : Placement a b O Y) (r : Placement a b O Z)
    (e : Orientation a b X Y) (f : Orientation a b Y Z) (h : Orientation a b X Z) :
    Agree (pair (directed G e) (directed G f)) (directed G h) := by
  have a := reads g p q e
  have b := reads g q r f
  have c := reads g p r h
  have pp := BoundaryPrefixAnchor.start_ready g p
  have qq := BoundaryPrefixAnchor.start_ready g q
  have rr := BoundaryPrefixAnchor.start_ready g r
  exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨(dr qq pp).1,(dr rr qq).1⟩)
    (pair_agree ⟨a.2,a.1⟩ ⟨b.2,b.1⟩)
    (NamedGraph.trans (dr rr pp).1 (cocycle g p q r) c)

#print axioms directed_ready
#print axioms antisymmetric
#print axioms directed_cocycle
#print axioms antisymmetric_names
#print axioms reads
#print axioms cocycle_names
#print axioms cocycle
end DirectedWindowCalculus
