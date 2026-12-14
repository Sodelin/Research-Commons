import SeamSpike
set_option autoImplicit false
namespace CrossingChord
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


open OrientedCut (neg)
open AdjacentSplice (same_trans)
open SegmentFTC (diffV cell)
open PlanarAlgebra (R I A B D pack)
open SeamSpike (aug Bounded)
open FreeSeam (Block glue)
open GaugeReplay (carryAdd)
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _


private theorem cancel (x y : Value) :
    AdjacentSplice.Same (add (add x y) (neg x)) y := by
  have e (a b : Int) : a+b+ -a=b := by rw [comm a,asc,inverse,Int.add_zero]
  dsimp only [AdjacentSplice.Same,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [distributeLeft _ _ x.d, slide x.v,timesComm y.d x.d,timesComm (-x.v),timesNeg,
    timesComm (x.d*y.d) x.v,e,slide y.v,slide y.v,slide x.d,slide x.d,timesComm y.d x.d]

theorem undo {m n : Value} (h : Same m n) (x y : Value) :
    Same (add (add m (neg x)) (add y (neg n))) (add y (neg x)) := by
  apply same_trans (carryAdd (carryAdd h (y:=neg x) (b:=neg x) rfl) (y:=add y (neg n)) (b:=add y (neg n)) rfl)
  rw [←assoc,assoc n,sym (neg x) y]
  exact cancel _ _

private theorem commute (s : Int) (h t : Vector) : mul s h t=mul s t h := by
  have e : R s (A h) (B h) (A t) (B t)=R s (A t) (B t) (A h) (B h) := by
    unfold R
    rw [timesComm (A h),slide,slide s (B t),timesComm (B h)]
  have f : I (A h) (B h) (A t) (B t)=I (A t) (B t) (A h) (B h) := by
    unfold I
    rw [comm,timesComm (A h),timesComm (B h)]
  have d := timesComm (D h) (D t)
  have pack_eq {a b c e f g : Int} {p : 0<c} {q : 0<g} (u : a=e) (v : b=f) (w : c=g) :
      pack a b c p=pack e f g q := by cases u; cases v; cases w;rfl
  exact pack_eq e f d

private theorem spread (x y z : Value) : Same (RealLinear.mul (add x y) z)
    (add (RealLinear.mul x z) (RealLinear.mul y z)) := by
  dsimp only [Same,RealLinear.mul,add,AdjacentSplice.plus]
  apply anti <;> simp only [distribute,distributeLeft,slide,switch,timesComm] <;> exact refl _

private theorem lin (x y : Value) (l r : Vector) :
    Same (SegmentFTC.linear x y (plus l r)) (add (SegmentFTC.linear x y l) (SegmentFTC.linear x y r)) := by
  apply same_trans (carryAdd (spread l.1 r.1 x) (spread l.2 r.2 y))
  rw [assoc,←assoc (RealLinear.mul r.1 x),sym (RealLinear.mul r.1 x),assoc (RealLinear.mul l.2 y),←assoc]
  exact rfl

theorem distributive (s : Int) (h l r : Vector) :
    EqV (mul s h (plus l r)) (plus (mul s h l) (mul s h r)) := by
  rw [commute s h,commute s h l,commute s h r]
  have p := SegmentFTC.coordinates s (plus l r) h
  have q := SegmentFTC.coordinates s l h
  have t := SegmentFTC.coordinates s r h
  exact ⟨same_trans p.1 (same_trans (lin _ _ l r) (carryAdd q.1.symm t.1.symm)),
    same_trans p.2 (same_trans (lin _ _ l r) (carryAdd q.2.symm t.2.symm))⟩

theorem split (s : Int) (h p v q w : Vector) (x b y : Value)
    (e : EqV (along p v b) (along q w b)) :
    EqV (mul s h (diffV (along q w y) (along p v x)))
      (plus (weight x b (mul s h v)) (weight b y (mul s h w))) := by
  have t := SegmentFTC.carry s h (show EqV (plus (diffV (along p v b) (along p v x))
    (diffV (along q w y) (along q w b))) (diffV (along q w y) (along p v x)) from
    ⟨undo e.1 _ _,undo e.2 _ _⟩)
  have f := distributive s h (diffV (along p v b) (along p v x)) (diffV (along q w y) (along q w b))
  have l := cell s p v h x b
  have r := cell s q w h b y
  exact ⟨same_trans t.1.symm (same_trans f.1 (carryAdd l.1 r.1)),
    same_trans t.2.symm (same_trans f.2 (carryAdd l.2 r.2))⟩
#print axioms undo
#print axioms distributive
#print axioms split

-- One seam. Blending means a tag on either side, not averaging.
variable {F G : Field} {p q h : Vector} {r : Value}
def sample (a b c : Value) (F G : Field) (p v q w : Vector) (t : Value) (h : Vector) :=
  (le a t ∧ le t b ∧ F (along p v t) h) ∨ (le b t ∧ le t c ∧ G (along q w t) h)

def cross (s : Int) (i : Bool) (a b c : Value) (F G : Field) (p v q w : Vector) (d : Value) :=
  (∃ t h, le a t ∧ le t b ∧ F (along p v t) h ∧ d=coord i (mul s h w)) ∨
  (∃ t h, le b t ∧ le t c ∧ G (along q w t) h ∧ d=coord i (mul s h v))

def envelope (s : Int) (i : Bool) (a b c : Value) (F G : Field) (p v q w : Vector) :=
  aug b (SegmentMesh.graph s F p v i) (SegmentMesh.graph s G q w i) (cross s i a b c F G p v q w)

inductive Span (b : Value) (p v q w : Vector) (x y : Value) : Vector → Prop where
  | left : le y b → Span b p v q w x y (diffV (along p v y) (along p v x))
  | right : le b x → Span b p v q w x y (diffV (along q w y) (along q w x))
  | both : le x b → le b y → Span b p v q w x y (diffV (along q w y) (along p v x))

inductive Read (s : Int) (a b c : Value) (F G : Field) (p v q w : Vector) :
    {x y : Value} → Grid k x y → Vector → Prop where
  | leaf {x y t : Value} {h d : Vector} {xy : le x y} {e : ¬Sep k x y} :
      sample a b c F G p v q w t h → Span b p v q w x y d →
      (∀ r, le x r → le r y → Near k r t) →
      Read s a b c F G p v q w (.leaf xy e) (mul s h d)
  | join {x y t : Value} {g : Grid k x y} {j : Grid k y t} {l r : Vector} :
      Read s a b c F G p v q w g l → Read s a b c F G p v q w j r →
      Read s a b c F G p v q w (.join g j) (plus l r)

def sums (s : Int) (i : Bool) (a b c : Value) (F G : Field) (p v q w : Vector) : Family :=
  fun n x => ∃ g : Grid (stage n) a c, ∃ u, Read s a b c F G p v q w g u ∧ x=coord i u

private theorem left (s : Int) (i : Bool) (ab : le a b) (bc : le b c) (hk : 0<k)
    (xy : le x y) (yb : le y b) (e : ¬Sep k x y)
    (d : sample a b c F G p v q w t h) (near : ∀ r, le x r → le r y → Near k r t) :
    Block (envelope s i a b c F G p v q w) a c k x y (WindowSlope.area x y (coord i (mul s h v))) := by
  refine ⟨.leaf xy e,.leaf ?_⟩
  rcases d with ⟨l,r,f⟩|⟨l,r,f⟩
  · exact ⟨t,l,trans r bc,.inl (.inl ⟨r,h,f,rfl⟩),near⟩
  refine ⟨b,ab,bc,.inr ⟨rfl,.inr ⟨t,h,l,r,f,rfl⟩⟩,?_⟩
  intro z u w
  exact ⟨fun bad => (near z u w).1 (CutMesh.right hk l bad),
    fun bad => noLt (trans w yb) (RelationalTail.pos hk bad)⟩

private theorem right (s : Int) (i : Bool) (ab : le a b) (bc : le b c) (hk : 0<k)
    (xy : le x y) (bx : le b x) (e : ¬Sep k x y)
    (d : sample a b c F G p v q w t h) (near : ∀ r, le x r → le r y → Near k r t) :
    Block (envelope s i a b c F G p v q w) a c k x y (WindowSlope.area x y (coord i (mul s h w))) := by
  refine ⟨.leaf xy e,.leaf ?_⟩
  rcases d with ⟨l,r,f⟩|⟨l,r,f⟩
  · refine ⟨b,ab,bc,.inr ⟨rfl,.inl ⟨t,h,l,r,f,rfl⟩⟩,?_⟩
    intro z u w
    exact ⟨fun bad => noLt (trans bx u) (RelationalTail.pos hk bad),
      fun bad => (near z u w).2 (CutMesh.left hk r bad)⟩
  exact ⟨t,trans ab l,r,.inl (.inr ⟨l,h,f,rfl⟩),near⟩

theorem embed {g : Grid k x y} (i : Bool) (ab : le a b) (bc : le b c) (hk : 0<k)
    (seam : EqV (along p v b) (along q w b)) (d : Read s a b c F G p v q w g u) :
    ∃ r, Block (envelope s i a b c F G p v q w) a c k x y r ∧ Same (coord i u) r := by
  induction d with
  | @leaf x y t h d xy e f span near =>
    cases span with
    | left yb =>
      refine ⟨_,left s i ab bc hk xy yb e f near,?_⟩
      cases i
      · exact (cell s p v h x y).2
      exact (cell s p v h x y).1
    | right bx =>
      refine ⟨_,right s i ab bc hk xy bx e f near,?_⟩
      cases i
      · exact (cell s q w h x y).2
      exact (cell s q w h x y).1
    | both xb by' =>
      have l := left s i ab bc hk xb (refl _) (fun bad => e (CutMesh.right hk by' bad)) f
        (fun _ r t => near _ r (trans t by'))
      have r := right s i ab bc hk by' (refl _) (fun bad => e (CutMesh.left hk xb bad)) f
        (fun _ r t => near _ (trans xb r) t)
      refine ⟨_,FreeSeam.join l r,?_⟩
      cases i
      · exact (split s h p v q w x b y seam).2
      exact (split s h p v q w x b y seam).1
  | join _ _ l r =>
    obtain ⟨_,f,m⟩ := l
    obtain ⟨_,g,n⟩ := r
    refine ⟨_,FreeSeam.join f g,?_⟩
    cases i <;> exact carryAdd m n
#print axioms embed

theorem span (b : Value) (p v q w : Vector) (x y : Value) : ∃ d, Span b p v q w x y d := by
  by_cases h : b.v*y.d<y.v*b.d
  · by_cases j : x.v*b.d<b.v*x.d
    · exact ⟨_,.both (weak j) (weak h)⟩
    exact ⟨_,.right (order j)⟩
  exact ⟨_,.left (order h)⟩

theorem every {g : Grid k x y} (s : Int)
    (d : MixedMesh.Read (glue b (SegmentMesh.graph s F p v i)
      (SegmentMesh.graph s G q w i)) a c g r) :
    ∃ u, Read s a b c F G p v q w g u := by
  induction d with
  | @leaf x y _ _ _ l =>
    obtain ⟨t,at',tc,f,near⟩ := l
    obtain ⟨_,u⟩ := span b p v q w x y
    rcases f with ⟨l,h,e,_⟩|⟨l,h,e,_⟩
    · exact ⟨_,.leaf (.inl ⟨at',l,e⟩) u near⟩
    exact ⟨_,.leaf (.inr ⟨l,tc,e⟩) u near⟩
  | join _ _ l r =>
    obtain ⟨_,e⟩ := l
    obtain ⟨_,f⟩ := r
    exact ⟨_,.join e f⟩

theorem identify (seam : EqV (along p v b) (along q w b))
    (l : FreePlan.Regular (SegmentMesh.graph s F p v i) a b)
    (r : FreePlan.Regular (SegmentMesh.graph s G q w i) b c)
    (d : Bounded (cross s i a b c F G p v q w)) :
    let S := sums s i a b c F G p v q w
    Ready S ∧ CutShape.IsCut S ∧ NamedGraph.Agree S
      (MixedMesh.base (glue b (SegmentMesh.graph s F p v i) (SegmentMesh.graph s G q w i)) a c) := by
  have sup : Supply (sums s i a b c F G p v q w) := by
    intro n
    obtain ⟨_,j,e,g,f⟩ := (FreePlan.join l r).1.2.1 n
    obtain ⟨_,t⟩ := every (s:=s) (i:=i) (p:=p) (q:=q) (v:=v) (w:=w) (F:=F) (G:=G) f
    exact ⟨_,j,e,g,_,t,rfl⟩
  have link : SegmentMesh.Link (sums s i a b c F G p v q w)
      (base (envelope s i a b c F G p v q w) a c) := by
    rintro n _ ⟨j,nj,g,_,e,rfl⟩
    obtain ⟨_,h,t⟩ := embed i (weak l.1) (weak r.1) (positive j) seam e
    exact ⟨_,⟨j,nj,h⟩,t⟩
  obtain ⟨f,g⟩ := SeamSpike.identify l r d sup link
  exact ⟨⟨sup,f⟩,CleanCut.cut sup f,g⟩

open PolygonMesh (Path Smooth)
theorem bounded (ab : lt a b) (l : Smooth (.edge ab F p v)) (s : Int) (i : Bool) (w : Vector) :
    Bounded (fun d => ∃ t h, le a t ∧ le t b ∧ F (along p v t) h ∧ d=coord i (mul s h w)) := by
  have j : Uniform (proj F p v (fun h => coord i (mul s h w))) a b := by
    cases i
    · exact SegmentFTC.uniform l.2.1 l.2.2 w.2 w.1 _ (fun h => (SegmentFTC.coordinates s h w).2)
    exact SegmentFTC.uniform l.2.1 l.2.2 w.1 (RealLinear.mul (MovingWindow.atom s) w.2) _
      (fun h => (SegmentFTC.coordinates s h w).1)
  have h := FreePlan.continuous ab (SegmentFTC.dense l.1 _) j
  obtain ⟨m,n,t⟩ := FixedBox.global ab h.2.1 h.2.2.1
  refine ⟨m,n,?_⟩
  rintro x ⟨y,z,l,r,f,g⟩
  exact t _ _ l r ⟨z,f,g⟩

theorem crossing (ab : lt a b) (bc : lt b c)
    (seam : EqV (along p v b) (along q w b))
    (l : Smooth (.edge ab F p v)) (r : Smooth (.edge bc G q w)) (s : Int) (i : Bool) :
    let P := Path.join (.edge ab F p v) (.edge bc G q w) seam
    let S := sums s i a b c F G p v q w
    Ready S ∧ CutShape.IsCut S ∧ ∀ x,
      (Lower S x ↔ Lower (PolygonMesh.aligned s i P) x) ∧
      (Upper S x ↔ Upper (PolygonMesh.aligned s i P) x) := by
  let L := Path.edge ab F p v
  let R := Path.edge bc G q w
  let P := Path.join L R seam
  have f := (PolygonMesh.regular L).mpr ((PolygonMesh.criterion L s i).mpr (PolygonMesh.continuous L l s i))
  have g := (PolygonMesh.regular R).mpr ((PolygonMesh.criterion R s i).mpr (PolygonMesh.continuous R r s i))
  have d := SeamSpike.union (bounded ab l s i w) (bounded bc r s i v)
  obtain ⟨e,t,h⟩ := identify (s:=s) (i:=i) (F:=F) (G:=G) (a:=a) (c:=c) seam f g d
  refine ⟨e,t,?_⟩
  intro x
  have a' := FixedSorted.both e.1 (FreePlan.join f g).1.2.1 h x
  have b' := PolygonMesh.tests P (PolygonMesh.continuous P ⟨l,r⟩ s i) x
  exact ⟨a'.1.trans b'.1.symm,a'.2.trans b'.2.symm⟩

#print axioms span
#print axioms every
#print axioms identify
#print axioms bounded
#print axioms crossing
end CrossingChord
