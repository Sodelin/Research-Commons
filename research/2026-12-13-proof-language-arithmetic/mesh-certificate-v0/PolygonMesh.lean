import MeshIntrinsic
import FreeReflection
import JoinAudit
set_option autoImplicit false
namespace PolygonMesh
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul)
open SegmentFTC (Field Hits along weight proj)
open SegmentMesh (coord plus)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Lower Upper Late Sep)
open CutAudit (lt)
open WindowSlope (le)
open StepMesh (Grid)
open MixedMesh (base stage)
open RationalDensity (Uniform)
open RateGate (Ready)
open EndpointMotion (add)
open MovingWindow (Near)
open PiecewiseMesh (pair)
open AdjacentSplice (Same)
variable {a b c t x y : Value} {z w u v j : Vector} {s k : Int} {i : Bool} {n : Nat}

-- Absolute parameter t, position p + t*v. The positive widths are in
-- parameter space only. Stationary edges, self-intersections, loops,
-- and jumps of field values or velocities at a vertex are allowed.
inductive Path : Value → Value → Vector → Vector → Type where
  | edge {a b : Value} (ab : lt a b) (F : Field) (p v : Vector) :
      Path a b (along p v a) (along p v b)
  | join {a b c : Value} {z u v w : Vector} (P : Path a b z u) (Q : Path b c v w)
      (seam : EqV u v) : Path a c z w

def aligned (s : Int) (i : Bool) : {a b : Value} → {z w : Vector} → Path a b z w → Family
  | a,b,_,_,.edge _ F p v => SegmentMesh.sums s F p v a b i
  | _,_,_,_,.join P Q _ => pair (aligned s i P) (aligned s i Q)

def graph (s : Int) (i : Bool) : {a b : Value} → {z w : Vector} → Path a b z w → RationalDensity.Graph
  | _,_,_,_,.edge _ F p v => SegmentMesh.graph s F p v i
  | _,_,_,_,@Path.join _ b _ _ _ _ _ P Q _ => FreeSeam.glue b (graph s i P) (graph s i Q)

def free (s : Int) (i : Bool) (P : Path a b z w) := base (graph s i P) a b

def Smooth : {a b : Value} → {z w : Vector} → Path a b z w → Prop
  | a,b,_,_,.edge _ F p v => Hits F p v a b ∧ Uniform (proj F p v Prod.fst) a b ∧
      Uniform (proj F p v Prod.snd) a b
  | _,_,_,_,.join P Q _ => Smooth P ∧ Smooth Q

theorem ordered (P : Path a b z w) : lt a b := by
  induction P with
  | edge ab _ _ _ => exact ab
  | @join a b c _ _ _ _ _ _ _ ab bc =>
    have h := ltScale c.pos ab
    have g := scale a.pos (weak bc)
    apply ltUnscale b.pos
    simp only [slide,timesComm,switch] at h g ⊢
    exact tri h g

theorem regular (P : Path a b z w) :
    FreePlan.Regular (graph s i P) a b ↔ Ready (free s i P) :=
  ⟨fun h => ⟨h.2.1,h.2.2.1⟩,fun h => FixedBox.regular.mpr ⟨ordered P,h⟩⟩

theorem pair_ready {L R : Family} :
    Ready (pair L R) ↔ Ready L ∧ Ready R := by
  constructor
  · rintro ⟨sup,close⟩
    obtain ⟨l,r⟩ := PiecewiseMesh.supply.mp sup
    obtain ⟨x,y⟩ := PiecewiseMesh.separate sup close
    exact ⟨⟨l,x⟩,⟨r,y⟩⟩
  rintro ⟨⟨l,x⟩,⟨r,y⟩⟩
  exact ⟨PiecewiseMesh.supply.mpr ⟨l,r⟩,PiecewiseMesh.close x y⟩

-- A converse as well: no cancellation of independently sampled bad edges.
theorem criterion (P : Path a b z w) (s : Int) (i : Bool) :
    Ready (free s i P) ↔ Ready (aligned s i P) := by
  induction P with
  | @edge a b ab F p v =>
    constructor
    · rintro ⟨sup,close⟩
      refine ⟨?_,SegmentMesh.criterion.mpr close⟩
      intro n
      obtain ⟨_,e⟩ := sup n
      obtain ⟨_,f,_⟩ := SegmentMesh.toSums (s:=s) (i:=i) (p:=p) (v:=v) (F:=F) e
      exact ⟨_,f⟩
    rintro ⟨sup,close⟩
    refine ⟨?_,SegmentMesh.criterion.mp close⟩
    intro n
    obtain ⟨_,e⟩ := sup n
    obtain ⟨_,f,_⟩ := SegmentMesh.toBase (s:=s) (i:=i) (p:=p) (v:=v) (F:=F) e
    exact ⟨_,f⟩
  | join P Q e l r =>
    apply Iff.trans (regular _).symm
    apply Iff.trans (FreeReflection.criterion (ordered P) (ordered Q))
    exact (and_congr ((regular P).trans l) ((regular Q).trans r)).trans pair_ready.symm

theorem continuous (P : Path a b z w) (h : Smooth P) (s : Int) (i : Bool) :
    Ready (aligned s i P) := by
  induction P with
  | edge ab F p v =>
    obtain ⟨sup,c,_⟩ := SegmentMesh.continuous (weak ab) h.1 h.2.1 h.2.2 s i
    exact ⟨sup,c⟩
  | join _ _ _ l r => exact pair_ready.mpr ⟨l h.1,r h.2⟩

theorem flatten (P : Path a b z w) (s : Int) (i : Bool) :
    SegmentMesh.Link (aligned s i P) (free s i P) := by
  induction P with
  | edge _ _ _ _ => exact fun _ _ => SegmentMesh.toBase
  | join P Q _ l r =>
    rintro n x ⟨m,nm,y,t,g,h,rfl⟩
    obtain ⟨u,lu,eu⟩ := l m y g
    obtain ⟨v,lv,ev⟩ := r m t h
    exact ⟨_,⟨m,nm,FreeReflection.flatten (weak (ordered P)) (weak (ordered Q))
      (PiecewiseMesh.assemble lu lv)⟩,GaugeReplay.carryAdd eu ev⟩

theorem tests (P : Path a b z w) (h : Ready (aligned s i P)) (p : Value) :
    (Lower (aligned s i P) p ↔ Lower (free s i P) p) ∧
    (Upper (aligned s i P) p ↔ Upper (free s i P) p) := by
  have f := (criterion P s i).mpr h
  apply FixedSorted.both h.1 f.1
  apply (RelationalTail.same_iff h.1 f.1 h.2 f.2).mpr
  apply JoinAudit.exact_enough h.1 f.1 h.2 f.2
  intro n
  obtain ⟨_,l⟩ := h.1 n
  obtain ⟨_,r,e⟩ := flatten P s i n _ l
  exact ⟨_,_,l,r,e⟩

#print axioms ordered
#print axioms regular
#print axioms pair_ready
#print axioms criterion
#print axioms continuous
#print axioms flatten
#print axioms tests

-- Aligned sums use the true segment displacement, with one shared
-- vector-valued field sample per cell; each edge can refine independently.
def Chords (s : Int) (n : Nat) : {a b : Value} → {z w : Vector} → Path a b z w → Vector → Prop
  | a,b,_,_,.edge _ F p v,u => ∃ m, n≤m ∧ ∃ g : Grid (stage m) a b,
      SegmentMesh.Read s F p v a b g u
  | _,_,_,_,.join P Q _,u => ∃ l r, Chords s n P l ∧ Chords s n Q r ∧ u=plus l r

private theorem joinCoord (l r : Vector) (i : Bool) :
    coord i (plus l r)=add (coord i l) (coord i r) := by cases i <;> rfl

theorem chords (P : Path a b z w) (s : Int) (i : Bool) (n : Nat) (x : Value) :
    Late (aligned s i P) n x ↔ ∃ u, Chords s n P u ∧ x=coord i u := by
  induction P generalizing x with
  | edge _ _ _ _ =>
    constructor
    · rintro ⟨m,nm,g,u,r,rfl⟩
      exact ⟨u,⟨m,nm,g,r⟩,rfl⟩
    rintro ⟨u,⟨m,nm,g,r⟩,rfl⟩
    exact ⟨m,nm,g,u,r,rfl⟩
  | join P Q _ l r =>
    constructor
    · rintro ⟨m,nm,y,t,e,h,rfl⟩
      obtain ⟨u,f,rfl⟩ := (l _).mp (RelationalTail.lower_cutoff nm e)
      obtain ⟨v,g,rfl⟩ := (r _).mp (RelationalTail.lower_cutoff nm h)
      exact ⟨_,⟨u,v,f,g,rfl⟩,(joinCoord u v i).symm⟩
    rintro ⟨_,⟨u,v,f,g,rfl⟩,rfl⟩
    rw [joinCoord]
    exact PiecewiseMesh.assemble ((l _).mpr ⟨u,f,rfl⟩) ((r _).mpr ⟨v,g,rfl⟩)

-- An unaligned cell uses the tangent at its tag even when the
-- cell crosses a vertex. No straight-chord equality is used there.
def Tangent (s : Int) (t : Value) : {a b : Value} → {z w : Vector} → Path a b z w → Vector → Prop
  | _,_,_,_,.edge _ F p v,u => ∃ h, F (along p v t) h ∧ u=mul s h v
  | _,_,_,_,@Path.join _ b _ _ _ _ _ P Q _,u =>
      (le t b ∧ Tangent s t P u) ∨ (le b t ∧ Tangent s t Q u)

theorem tangent (P : Path a b z w) (s : Int) (i : Bool) (t x : Value) :
    graph s i P t x ↔ ∃ u, Tangent s t P u ∧ x=coord i u := by
  induction P with
  | edge _ _ _ _ =>
    constructor
    · rintro ⟨h,f,rfl⟩
      exact ⟨_,⟨h,f,rfl⟩,rfl⟩
    rintro ⟨_,⟨h,f,rfl⟩,rfl⟩
    exact ⟨h,f,rfl⟩
  | join P Q _ l r =>
    constructor
    · rintro (⟨e,f⟩|⟨e,f⟩)
      · obtain ⟨_,q,g⟩ := l.mp f
        exact ⟨_,.inl ⟨e,q⟩,g⟩
      obtain ⟨_,q,g⟩ := r.mp f
      exact ⟨_,.inr ⟨e,q⟩,g⟩
    rintro ⟨u,(⟨e,f⟩|⟨e,f⟩),g⟩
    · exact .inl ⟨e,l.mpr ⟨u,f,g⟩⟩
    exact .inr ⟨e,r.mpr ⟨u,f,g⟩⟩

inductive Read (s : Int) (P : Path a b z w) : {x y : Value} → Grid k x y → Vector → Prop where
  | leaf {x y t : Value} {h : Vector} {xy : le x y} {e : ¬Sep k x y} :
      le a t → le t b → Tangent s t P h → (∀ r, le x r → le r y → Near k r t) →
      Read s P (Grid.leaf xy e) (weight x y h)
  | join {x y t : Value} {g : Grid k x y} {j : Grid k y t} {l r : Vector} :
      Read s P g l → Read s P j r → Read s P (.join g j) (plus l r)

private theorem weightCoord (x y : Value) (v : Vector) (i : Bool) :
    coord i (weight x y v)=WindowSlope.area x y (coord i v) := by cases i <;> rfl

variable {P : Path a b z w} {g : Grid k x y}
theorem project (e : Read s P g u) (i : Bool) :
    MixedMesh.Read (graph s i P) a b g (coord i u) := by
  induction e with
  | leaf l r f h =>
    rw [weightCoord]
    exact .leaf ⟨_,l,r,(tangent P s i _ _).mpr ⟨_,f,rfl⟩,h⟩
  | join _ _ l r =>
    rw [joinCoord]
    exact .join l r

theorem lift (e : MixedMesh.Read (graph s i P) a b g t) :
    ∃ u, Read s P g u ∧ t=coord i u := by
  induction e with
  | leaf h =>
    obtain ⟨_,l,r,f,w⟩ := h
    obtain ⟨u,j,rfl⟩ := (tangent P s i _ _).mp f
    exact ⟨_,.leaf l r j w,(weightCoord _ _ _ _).symm⟩
  | join _ _ l r =>
    obtain ⟨u,q,rfl⟩ := l
    obtain ⟨v,f,rfl⟩ := r
    exact ⟨_,.join q f,(joinCoord _ _ _).symm⟩

theorem unaligned (P : Path a b z w) (s : Int) (i : Bool) (n : Nat) (x : Value) :
    free s i P n x ↔ ∃ g : Grid (stage n) a b, ∃ u, Read s P g u ∧ x=coord i u := by
  constructor
  · rintro ⟨g,e⟩
    exact ⟨g,lift e⟩
  rintro ⟨g,u,h,rfl⟩
  exact ⟨g,project h i⟩

theorem every (h : Ready (aligned s i P)) (hk : 0<k) (g : Grid k a b) :
    ∃ u, Read s P g u := by
  have d := (MixedCriterion.support ((criterion P s i).mpr h).1).2
  obtain ⟨_,e⟩ := MixedMesh.readable d hk (refl _) (refl _) g
  obtain ⟨_,r,_⟩ := lift (P:=P) (s:=s) (i:=i) e
  exact ⟨_,r⟩

#print axioms chords
#print axioms tangent
#print axioms project
#print axioms lift
#print axioms unaligned
#print axioms every

-- The intrinsic signed threshold recursion uses one completed-tag
-- integral per edge and ordinary strict sum tests at each vertex.
open IntrinsicGauge (Low High)
open RationalDensity (assignment)
def Covered : {a b : Value} → {z w : Vector} → Path a b z w → Prop
  | a,b,_,_,.edge _ _ _ _ => GaugeBar.Bar a b
  | _,_,_,_,.join P Q _ => Covered P ∧ Covered Q

def low (s : Int) (i : Bool) : {a b : Value} → {z w : Vector} → Path a b z w → Value → Prop
  | a,b,_,_,.edge _ F p v,x => Low (assignment (SegmentMesh.graph s F p v i) a b) a b x
  | _,_,_,_,.join P Q _,x => ∃ y t, low s i P y ∧ low s i Q t ∧ lt x (add y t)

def high (s : Int) (i : Bool) : {a b : Value} → {z w : Vector} → Path a b z w → Value → Prop
  | a,b,_,_,.edge _ F p v,x => High (assignment (SegmentMesh.graph s F p v i) a b) a b x
  | _,_,_,_,.join P Q _,x => ∃ y t, high s i P y ∧ high s i Q t ∧ lt (add y t) x

theorem intrinsic (P : Path a b z w) (h : Smooth P) (bar : Covered P) (s : Int) (i : Bool)
    (x : Value) :
    (Lower (aligned s i P) x ↔ low s i P x) ∧ (Upper (aligned s i P) x ↔ high s i P x) := by
  induction P generalizing x with
  | edge ab F p v => exact MeshIntrinsic.segment (weak ab) bar h.1 h.2.1 h.2.2 s i x
  | join P Q e l r =>
    have q := continuous (.join P Q e) h s i
    have t := PiecewiseMesh.addition (L:=aligned s i P) (R:=aligned s i Q) q.1 q.2 x
    have f := l h.1 bar.1
    have g := r h.2 bar.2
    constructor
    · apply t.1.trans
      constructor
      · rintro ⟨y,v,m,n,u⟩
        exact ⟨y,v,(f y).1.mp m,(g v).1.mp n,u⟩
      rintro ⟨y,v,m,n,u⟩
      exact ⟨y,v,(f y).1.mpr m,(g v).1.mpr n,u⟩
    apply t.2.trans
    constructor
    · rintro ⟨y,v,m,n,u⟩
      exact ⟨y,v,(f y).2.mp m,(g v).2.mp n,u⟩
    rintro ⟨y,v,m,n,u⟩
    exact ⟨y,v,(f y).2.mpr m,(g v).2.mpr n,u⟩

theorem polygon (P : Path a b z w) (h : Smooth P) (bar : Covered P) (s : Int) (i : Bool) :
    Ready (free s i P) ∧ CutShape.IsCut (free s i P) ∧ ∀ x,
      (Lower (free s i P) x ↔ low s i P x) ∧ (Upper (free s i P) x ↔ high s i P x) := by
  have c := continuous P h s i
  have r := (criterion P s i).mpr c
  refine ⟨r,CleanCut.cut r.1 r.2,?_⟩
  intro x
  have t := tests P c x
  have u := intrinsic P h bar s i x
  exact ⟨t.1.symm.trans u.1,t.2.symm.trans u.2⟩

#print axioms intrinsic
#print axioms polygon
end PolygonMesh
