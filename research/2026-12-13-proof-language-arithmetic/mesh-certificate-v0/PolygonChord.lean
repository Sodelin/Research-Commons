import CrossingChord
set_option autoImplicit false
namespace PolygonChord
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
private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)



open PolygonMesh (Path Smooth ordered)
open RationalDensity (Graph)
open MixedMesh (Spot)
variable {P : Path a b z w} {B' : Value → Prop} {d e h X Y : Vector} {r l : Value}

def Sample (t : Value) (h : Vector) : {a b : Value} → {z w : Vector} → Path a b z w → Prop
  | a,b,_,_,.edge _ F p v => le a t ∧ le t b ∧ F (along p v t) h
  | _,_,_,_,.join P Q _ => Sample t h P ∨ Sample t h Q

def Part (x y : Value) (v : Vector) : {a b : Value} → {z w : Vector} → Path a b z w → Prop
  | a,b,_,_,.edge _ _ _ w => le a x ∧ le y b ∧ v=w
  | _,_,_,_,.join P Q _ => Part x y v P ∨ Part x y v Q

def env (s : Int) (i : Bool) (B : Value → Prop) :
    {a b : Value} → {z w : Vector} → Path a b z w → Graph
  | _,_,_,_,.edge _ F p v => SegmentMesh.graph s F p v i
  | _,_,_,_,@Path.join _ b _ _ _ _ _ P Q _ => aug b (env s i B P) (env s i B Q) B

def Permits (s : Int) (i : Bool) (B : Value → Prop) (P : Path a b z w) :=
  ∀ t h, Sample t h P → ∀ x y v, Part x y v P → B (coord i (mul s h v))

theorem sample_bounds (e : Sample t h P) : le a t ∧ le t b := by
  induction P with
  | edge _ _ _ _ => exact ⟨e.1,e.2.1⟩
  | join P Q _ l r =>
    rcases e with e|e
    · exact ⟨(l e).1,trans (l e).2 (weak (ordered Q))⟩
    exact ⟨trans (weak (ordered P)) (r e).1,(r e).2⟩

theorem part_bounds (e : Part x y v P) : le a x ∧ le y b := by
  induction P with
  | edge _ _ _ _ => exact ⟨e.1,e.2.1⟩
  | join P Q _ l r =>
    rcases e with e|e
    · exact ⟨(l e).1,trans (l e).2 (weak (ordered Q))⟩
    exact ⟨trans (weak (ordered P)) (r e).1,(r e).2⟩

-- If the tag is in a different subtree, relocate it to their separating
-- vertex. No change of the actual field or velocity is made.
theorem locate (hk : 0<k) (permit : Permits s i B' P)
    (f : Sample t h P) (g : Part x y v P) (near : ∀ r, le x r → le r y → Near k r t) :
    Spot (env s i B' P) a b k x y (coord i (mul s h v)) := by
  induction P with
  | edge _ _ _ _ =>
    obtain ⟨_,_,rfl⟩ := g
    exact ⟨t,f.1,f.2.1,⟨h,f.2.2,rfl⟩,near⟩
  | @join a b c _ _ _ _ P Q seam l r =>
    have ab := weak (ordered P)
    have bc := weak (ordered Q)
    have val := permit _ _ f _ _ _ g
    rcases f with f|f <;> rcases g with g|g
    · obtain ⟨m,am,mb,e,p⟩ := l (fun _ _ u _ _ _ v => permit _ _ (.inl u) _ _ _ (.inl v)) f g
      exact ⟨m,am,trans mb bc,.inl (.inl ⟨mb,e⟩),p⟩
    · refine ⟨b,ab,bc,.inr ⟨rfl,val⟩,?_⟩
      intro z u w
      exact ⟨fun bad => noLt (trans (part_bounds (P:=Q) g).1 u) (RelationalTail.pos hk bad),
        fun bad => (near z u w).2 (CutMesh.left hk (sample_bounds (P:=P) f).2 bad)⟩
    · refine ⟨b,ab,bc,.inr ⟨rfl,val⟩,?_⟩
      intro z u w
      exact ⟨fun bad => (near z u w).1 (CutMesh.right hk (sample_bounds (P:=Q) f).1 bad),
        fun bad => noLt (trans w (part_bounds (P:=P) g).2) (RelationalTail.pos hk bad)⟩
    obtain ⟨m,bm,mc,e,p⟩ := r (fun _ _ u _ _ _ v => permit _ _ (.inr u) _ _ _ (.inr v)) f g
    exact ⟨m,trans ab bm,mc,.inl (.inr ⟨bm,e⟩),p⟩

-- Every chord uses the actual endpoint positions. At a split the two
-- encodings of the common vertex may have unrelated denominators.
inductive Span : {a b : Value} → {z w : Vector} → Path a b z w → Value → Value → Vector → Vector → Prop where
  | edge {a b x y : Value} {ab : lt a b} {F : Field} {p v : Vector} :
    le a x → le y b → Span (.edge ab F p v) x y (along p v x) (along p v y)
  | left {a b c x y : Value} {z u v w X Y : Vector} {P : Path a b z u} {Q : Path b c v w} {e : EqV u v} :
    Span P x y X Y → Span (.join P Q e) x y X Y
  | right {a b c x y : Value} {z u v w X Y : Vector} {P : Path a b z u} {Q : Path b c v w} {e : EqV u v} :
    Span Q x y X Y → Span (.join P Q e) x y X Y
  | both {a b c x y : Value} {z u v w X Y : Vector} {P : Path a b z u} {Q : Path b c v w} {e : EqV u v} :
    le x b → le b y → Span P x b X u → Span Q b y v Y → Span (.join P Q e) x y X Y

theorem total (P : Path a b z w) (ax : le a x) (xy : le x y) (yb : le y b) :
    ∃ X Y, Span P x y X Y ∧ (x=a → X=z) ∧ (y=b → Y=w) := by
  induction P generalizing x y with
  | edge ab F p v =>
    exact ⟨_,_,.edge ax yb,fun e => congrArg _ e,fun e => congrArg _ e⟩
  | @join a b c z u v w P Q e l r =>
    by_cases by' : b.v*y.d<y.v*b.d
    · by_cases xb : x.v*b.d<b.v*x.d
      · obtain ⟨X,_,f,h,g⟩ := l ax (weak xb) (refl _)
        obtain ⟨_,Y,k,j,t⟩ := r (refl _) (weak by') yb
        rw [g rfl] at f
        rw [j rfl] at k
        exact ⟨_,_,.both (weak xb) (weak by') f k,h,t⟩
      obtain ⟨_,_,f,_,g⟩ := r (order xb) xy yb
      exact ⟨_,_,.right f,fun h => False.elim (noLt (show le b a from h ▸ order xb) (ordered P)),g⟩
    obtain ⟨_,_,f,h,_⟩ := l ax xy (order by')
    exact ⟨_,_,.left f,h,fun g => False.elim (noLt (show le c b from g ▸ order by') (ordered Q))⟩

#print axioms locate
#print axioms total

private theorem joinCoord (u v : Vector) (i : Bool) :
    coord i (plus u v) = add (coord i u) (coord i v) := by cases i <;> rfl

theorem split (s : Int) (i : Bool) (h X Y : Vector) (e : EqV u v) :
    Same (coord i (mul s h (diffV Y X)))
      (add (coord i (mul s h (diffV u X))) (coord i (mul s h (diffV Y v)))) := by
  have d := SegmentFTC.carry s h (show EqV (plus (diffV u X) (diffV Y v)) (diffV Y X) from
    ⟨CrossingChord.undo e.1 _ _,CrossingChord.undo e.2 _ _⟩)
  have t := CrossingChord.distributive s h (diffV u X) (diffV Y v)
  rw [←joinCoord]
  cases i
  · exact same_trans d.2.symm t.2
  exact same_trans d.1.symm t.1

theorem refineCell {G : Graph} {a' b' : Value}
    (hk : 0<k) (span : Span P x y X Y) (xy : le x y) (e : ¬Sep k x y)
    (spots : ∀ l r v, le x l → le r y → Part l r v P → Spot G a' b' k l r (coord i (mul s h v))) :
    ∃ t, Block G a' b' k x y t ∧ Same (coord i (mul s h (diffV Y X))) t := by
  induction span with
  | @edge _ _ x y _ _ p v ax yb =>
    refine ⟨_,⟨.leaf xy e,.leaf (spots x y v (refl _) (refl _) ⟨ax,yb,rfl⟩)⟩,?_⟩
    cases i
    · exact (cell s p v h x y).2
    exact (cell s p v h x y).1
  | left _ f => exact f xy e (fun _ _ _ a b g => spots _ _ _ a b (.inl g))
  | right _ f => exact f xy e (fun _ _ _ a b g => spots _ _ _ a b (.inr g))
  | @both _ _ _ _ _ _ _ _ _ x y _ _ seam xb by' _ _ f g =>
    obtain ⟨_,p,l⟩ := f xb (fun bad => e (CutMesh.right hk by' bad))
      (fun _ _ _ a b u => spots _ _ _ a (trans b by') (.inl u))
    obtain ⟨_,q,r⟩ := g by' (fun bad => e (CutMesh.left hk xb bad))
      (fun _ _ _ a b u => spots _ _ _ (trans xb a) b (.inr u))
    exact ⟨_,FreeSeam.join p q,same_trans (split s i h x y seam) (carryAdd l r)⟩

inductive Read (s : Int) (P : Path a b z w) : {x y : Value} → Grid k x y → Vector → Prop where
  | leaf {x y t : Value} {h X Y : Vector} {xy : le x y} {e : ¬Sep k x y} :
      Sample t h P → Span P x y X Y → (∀ r, le x r → le r y → Near k r t) →
      Read s P (.leaf xy e) (mul s h (diffV Y X))
  | join {x y t : Value} {g : Grid k x y} {j : Grid k y t} {l r : Vector} :
      Read s P g l → Read s P j r → Read s P (.join g j) (plus l r)

def sums (s : Int) (i : Bool) (P : Path a b z w) : Family :=
  fun n x => ∃ g : Grid (stage n) a b, ∃ u, Read s P g u ∧ x=coord i u

theorem embed {g : Grid k x y} (hk : 0<k) (permit : Permits s i B' P)
    (f : Read s P g u) :
    ∃ t, Block (env s i B' P) a b k x y t ∧ Same (coord i u) t := by
  induction f with
  | @leaf _ _ _ _ _ _ xy e tag span near =>
    exact refineCell hk span xy e (fun _ _ _ xl ry q =>
      locate hk permit tag q (fun _ lr rt => near _ (trans xl lr) (trans rt ry)))
  | join _ _ l r =>
    obtain ⟨_,f,m⟩ := l
    obtain ⟨_,g,n⟩ := r
    refine ⟨_,FreeSeam.join f g,?_⟩
    rw [joinCoord]
    exact carryAdd m n

theorem fromGraph (at' : le a t) (tb : le t b) (g : PolygonMesh.graph s i P t r) :
    ∃ h, Sample t h P := by
  induction P with
  | edge _ _ _ _ =>
    obtain ⟨h,f,_⟩ := g
    exact ⟨h,at',tb,f⟩
  | join _ _ _ l r =>
    rcases g with ⟨f,g⟩|⟨f,g⟩
    · obtain ⟨_,e⟩ := l at' f g
      exact ⟨_,.inl e⟩
    obtain ⟨_,e⟩ := r f tb g
    exact ⟨_,.inr e⟩

theorem every {g : Grid k x y} (ax : le a x) (yb : le y b)
    (f : MixedMesh.Read (PolygonMesh.graph s i P) a b g t) : ∃ u, Read s P g u := by
  induction f with
  | @leaf _ _ _ xy _ h =>
    obtain ⟨_,at',tb,e,near⟩ := h
    obtain ⟨_,m⟩ := fromGraph at' tb e
    obtain ⟨_,_,g,_⟩ := total P ax xy yb
    exact ⟨_,.leaf m g near⟩
  | @join _ _ _ _ _ g h _ _ l r =>
    obtain ⟨_,f⟩ := l ax (trans (StepMesh.ordered h) yb)
    obtain ⟨_,e⟩ := r (trans ax (StepMesh.ordered g)) yb
    exact ⟨_,.join f e⟩

#print axioms split
#print axioms refineCell
#print axioms embed
#print axioms fromGraph
#print axioms every

theorem includeGraph (B : Value → Prop) (g : PolygonMesh.graph s i P t r) :
    env s i B P t r := by
  induction P with
  | edge _ _ _ _ => exact g
  | join _ _ _ l r =>
    rcases g with ⟨f,g⟩|⟨f,g⟩
    · exact .inl (.inl ⟨f,l g⟩)
    exact .inl (.inr ⟨f,r g⟩)

theorem includeFree (B : Value → Prop) :
    SegmentMesh.Link (PolygonMesh.free s i P) (base (env s i B P) a b) := by
  rintro n z ⟨j,nj,e⟩
  exact ⟨z,⟨j,nj,FreeSeam.keep e (fun _ _ a b g _ _ _ _ => ⟨a,b,includeGraph B g⟩)⟩,rfl⟩

theorem enlarged (c : Ready (PolygonMesh.aligned s i P)) (d : Bounded B') :
    FreePlan.Regular (env s i B' P) a b := by
  induction P with
  | edge ab F p v =>
    exact (PolygonMesh.regular (.edge ab F p v)).mpr
      ((PolygonMesh.criterion (.edge ab F p v) s i).mpr c)
  | join P Q e l r =>
    have h := (PolygonMesh.criterion (.join P Q e) s i).mpr c
    obtain ⟨f,g⟩ := PolygonMesh.pair_ready.mp (show Ready
      (pair (PolygonMesh.aligned s i P) (PolygonMesh.aligned s i Q)) from c)
    refine FixedBox.regular.mpr ⟨ordered (.join P Q e),?_,SeamSpike.stable (l f) (r g) d⟩
    intro n
    obtain ⟨_,t⟩ := h.1 n
    obtain ⟨_,m,_⟩ := includeFree (s:=s) (i:=i) (P:=.join P Q e) B' n _ t
    exact ⟨_,m⟩

-- The weak theorem does not require continuity or a prescribed sampling
-- function. Only per-coordinate mesh convergence and a box containing
-- all cross-products of supplied values with descendant velocities.
theorem identify (c : Ready (PolygonMesh.aligned s i P)) (d : Bounded B')
    (permit : Permits s i B' P) :
    Ready (sums s i P) ∧ CutShape.IsCut (sums s i P) ∧
    NamedGraph.Agree (sums s i P) (PolygonMesh.free s i P) := by
  have f := (PolygonMesh.criterion P s i).mpr c
  have u := (enlarged c d).2
  have sup : Supply (sums s i P) := by
    intro n
    obtain ⟨_,j,nj,g,e⟩ := f.1 n
    obtain ⟨_,m⟩ := every (P:=P) (s:=s) (i:=i) (refl _) (refl _) e
    exact ⟨_,j,nj,g,_,m,rfl⟩
  have link : SegmentMesh.Link (sums s i P) (base (env s i B' P) a b) := by
    rintro n _ ⟨j,nj,g,_,e,rfl⟩
    obtain ⟨_,q,t⟩ := embed (positive j) permit e
    exact ⟨_,⟨j,nj,q⟩,t⟩
  obtain ⟨x,m⟩ := SeamSpike.squeeze sup u.2.1 link
  obtain ⟨_,l,r⟩ := SeamSpike.squeeze f.1 u.2.1 (includeFree B')
  exact ⟨⟨sup,x⟩,CleanCut.cut sup x,NamedGraph.trans u.1 m ⟨r,l⟩⟩

theorem fixed (P : Path a b z w) (d : Smooth P) (s : Int) (i : Bool) (v : Vector) :
    ∃ B, Bounded B ∧ ∀ t h, Sample t h P → B (coord i (mul s h v)) := by
  induction P with
  | edge ab F p u =>
    exact ⟨_,CrossingChord.bounded ab d s i v,fun t h e => ⟨t,h,e.1,e.2.1,e.2.2,rfl⟩⟩
  | join _ _ _ l r =>
    obtain ⟨_,t,f⟩ := l d.1
    obtain ⟨_,u,g⟩ := r d.2
    refine ⟨_,SeamSpike.union t u,?_⟩
    rintro x h (e|e)
    · exact .inl (f x h e)
    exact .inr (g x h e)

theorem products (P : Path a b z w) (d : Smooth P) (s : Int) (i : Bool)
    (Q : Path x y X Y) :
    ∃ B, Bounded B ∧ ∀ t h, Sample t h P → ∀ l r v, Part l r v Q → B (coord i (mul s h v)) := by
  induction Q with
  | edge _ _ _ v =>
    obtain ⟨_,q,f⟩ := fixed P d s i v
    refine ⟨_,q,?_⟩
    rintro t h e l r v ⟨_,_,rfl⟩
    exact f t h e
  | join _ _ _ l r =>
    obtain ⟨_,t,f⟩ := l
    obtain ⟨_,u,g⟩ := r
    refine ⟨_,SeamSpike.union t u,?_⟩
    rintro x h e a b v (m|m)
    · exact .inl (f x h e a b v m)
    exact .inr (g x h e a b v m)

theorem polygon (P : Path a b z w) (d : Smooth P) (s : Int) (i : Bool) :
    Ready (sums s i P) ∧ CutShape.IsCut (sums s i P) ∧ ∀ x,
      (Lower (sums s i P) x ↔ Lower (PolygonMesh.aligned s i P) x) ∧
      (Upper (sums s i P) x ↔ Upper (PolygonMesh.aligned s i P) x) := by
  obtain ⟨_,h,q⟩ := products P d s i P
  have c := PolygonMesh.continuous P d s i
  obtain ⟨r,t,g⟩ := identify c h q
  refine ⟨r,t,?_⟩
  intro x
  have l := FixedSorted.both r.1 ((PolygonMesh.criterion P s i).mpr c).1 g x
  have u := PolygonMesh.tests P c x
  exact ⟨l.1.trans u.1.symm,l.2.trans u.2.symm⟩

#print axioms includeGraph
#print axioms includeFree
#print axioms enlarged
#print axioms identify
#print axioms fixed
#print axioms products
#print axioms polygon

theorem allGrids (c : Ready (PolygonMesh.aligned s i P)) (hk : 0<k) (g : Grid k a b) :
    ∃ u, Read s P g u := by
  have d := (MixedCriterion.support ((PolygonMesh.criterion P s i).mpr c).1).2
  obtain ⟨_,m⟩ := MixedMesh.readable d hk (refl _) (refl _) g
  exact every (i:=i) (refl _) (refl _) m

theorem control (c : Ready (PolygonMesh.aligned s i P)) (d : Bounded B')
    (permit : Permits s i B' P) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ j l, m≤j → m≤l → ∀ (g : Grid j a b) (r : Grid l a b) u w,
      Read s P g u → Read s P r w → Near k (coord i u) (coord i w) := by
  obtain ⟨n,f⟩ := (enlarged c d).2.2.1 k hk
  refine ⟨stage n,positive n,?_⟩
  intro j l mj ml g r u w p q
  obtain ⟨x,h,e⟩ := embed (tri (positive n) mj) permit p
  obtain ⟨y,t,v⟩ := embed (tri (positive n) ml) permit q
  have a' : Late (base (env s i B' P) a b) n x :=
    ⟨n,Nat.le_refl _,FreeReflection.weaken (positive n) mj h⟩
  have b' : Late (base (env s i B' P) a b) n y :=
    ⟨n,Nat.le_refl _,FreeReflection.weaken (positive n) ml t⟩
  exact ⟨fun bad => f y x b' a' (GaugeReplay.carrySep e v bad),
    fun bad => f x y a' b' (GaugeReplay.carrySep v e bad)⟩

-- Both coordinates on the same arbitrary pair of grids, at any
-- integer mesh resolutions above a single common threshold.
theorem convergence (P : Path a b z w) (d : Smooth P) (s : Int) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ j l, m≤j → m≤l → ∀ (g : Grid j a b) (r : Grid l a b) u w,
      Read s P g u → Read s P r w → PlanarFTC.Box k u w := by
  obtain ⟨_,h,q⟩ := products P d s true P
  obtain ⟨_,f,g⟩ := products P d s false P
  obtain ⟨m,hm,c⟩ := control (PolygonMesh.continuous P d s true) h q hk
  obtain ⟨n,hn,r⟩ := control (PolygonMesh.continuous P d s false) f g hk
  have s₁ := orderJoin (refl m) (weak hn)
  rw [Int.add_zero] at s₁
  have s₂ := orderJoin (refl n) (weak hm)
  rw [Int.add_zero,comm n] at s₂
  refine ⟨_,tri hm s₁,?_⟩
  intro j l mj ml G H u w p q
  exact ⟨c j l (tri s₁ mj) (tri s₁ ml) G H u w p q,r j l (tri s₂ mj) (tri s₂ ml) G H u w p q⟩

theorem intrinsic (P : Path a b z w) (d : Smooth P) (bar : PolygonMesh.Covered P)
    (s : Int) (i : Bool) (x : Value) :
    (Lower (sums s i P) x ↔ PolygonMesh.low s i P x) ∧
    (Upper (sums s i P) x ↔ PolygonMesh.high s i P x) := by
  have t := (polygon P d s i).2.2 x
  have q := PolygonMesh.intrinsic P d bar s i x
  exact ⟨t.1.trans q.1,t.2.trans q.2⟩

#print axioms allGrids
#print axioms control
#print axioms convergence
#print axioms intrinsic
end PolygonChord
