import PolygonChord
set_option autoImplicit false
namespace ChordReflection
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

open PolygonChord (Read Part Span Sample sums Permits)
private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)


private theorem promote {i : Int} (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)



theorem tangent (s : Int) (i : Bool) (tag : Sample t h P) :
    ∃ v, PolygonMesh.graph s i P t v := by
  induction P with
  | edge _ _ _ _ => exact ⟨_,h,tag.2.2,rfl⟩
  | join P Q e l r =>
    rcases tag with f|f
    · obtain ⟨_,g⟩ := l f
      exact ⟨_,.inl ⟨(PolygonChord.sample_bounds (P:=P) f).2,g⟩⟩
    obtain ⟨_,g⟩ := r f
    exact ⟨_,.inr ⟨(PolygonChord.sample_bounds (P:=Q) f).1,g⟩⟩

theorem reuse {g : Grid k x y} (i : Bool) (d : Read s P g u) :
    ∃ r, MixedMesh.Read (PolygonMesh.graph s i P) a b g r := by
  induction d with
  | leaf tag _ near =>
    obtain ⟨_,r⟩ := tangent s i tag
    have t := PolygonChord.sample_bounds tag
    exact ⟨_,.leaf ⟨_,t.1,t.2,r,near⟩⟩
  | join _ _ l r =>
    obtain ⟨_,h⟩ := l
    obtain ⟨_,g⟩ := r
    exact ⟨_,.join h g⟩

theorem alignedSupply (h : Supply (PolygonMesh.free s i P)) :
    Supply (PolygonMesh.aligned s i P) := by
  induction P with
  | @edge a b ab F p v =>
    intro n
    obtain ⟨_,e⟩ := h n
    obtain ⟨_,g,_⟩ := SegmentMesh.toSums (s:=s) (i:=i) (F:=F) (p:=p) (v:=v) e
    exact ⟨_,g⟩
  | join P Q _ l r =>
    obtain ⟨f,g⟩ := FreeReflection.support (G:=PolygonMesh.graph s i P) (H:=PolygonMesh.graph s i Q)
      (ordered P) (ordered Q) h
    exact PiecewiseMesh.supply.mpr ⟨l f,r g⟩

theorem supply (h : Supply (sums s i P)) : Supply (PolygonMesh.aligned s i P) := by
  apply alignedSupply
  intro n
  obtain ⟨_,j,nj,g,_,e,_⟩ := h n
  obtain ⟨_,r⟩ := reuse i e
  exact ⟨_,j,nj,g,r⟩

-- Embedding the old aligned readings preserves the full vector,
-- not merely its rational representation or a limit.
theorem embL {P : Path a b z u} {Q : Path b c v w} {e : EqV u v} {g : Grid k x y}
    (h : Read s P g d) : Read s (.join P Q e) g d := by
  induction h with
  | leaf tag span near => exact .leaf (.inl tag) (.left span) near
  | join _ _ l r => exact .join l r

theorem embR {P : Path a b z u} {Q : Path b c v w} {e : EqV u v} {g : Grid k x y}
    (h : Read s Q g d) : Read s (.join P Q e) g d := by
  induction h with
  | leaf tag span near => exact .leaf (.inr tag) (.right span) near
  | join _ _ l r => exact .join l r

theorem edge {ab : lt a b} {F : Field} {p : Vector} {g : Grid k x y}
    (ax : le a x) (yb : le y b) (f : SegmentMesh.Read s F p v a b g u) :
    Read s (.edge ab F p v) g u := by
  induction f with
  | leaf l r tag near => exact .leaf ⟨l,r,tag⟩ (.edge ax yb) near
  | @join _ _ _ f g _ _ _ _ l r =>
    exact .join (l ax (trans (StepMesh.ordered g) yb)) (r (trans ax (StepMesh.ordered f)) yb)

theorem lower {j : Int} (hj : 0<j) (jk : j≤k) {g : Grid k x y} (f : Read s P g u) :
    ∃ r : Grid j x y, Read s P r u := by
  induction f with
  | @leaf _ _ _ _ _ _ xy fine tag span near =>
    refine ⟨.leaf xy (fun bad => fine (promote hj jk bad)),.leaf tag span ?_⟩
    intro t l r
    have h := near t l r
    exact ⟨fun bad => h.1 (promote hj jk bad),fun bad => h.2 (promote hj jk bad)⟩
  | join _ _ l r =>
    obtain ⟨_,f⟩ := l
    obtain ⟨_,g⟩ := r
    exact ⟨_,.join f g⟩

theorem aligned (f : PolygonMesh.Chords s n P u) : ∃ g : Grid (stage n) a b, Read s P g u := by
  induction P generalizing u with
  | edge ab F p v =>
    obtain ⟨m,nm,g,t⟩ := f
    exact lower (positive n) (stageLe nm) (edge (ab:=ab) (refl _) (refl _) t)
  | join _ _ _ l r =>
    obtain ⟨_,_,p,q,rfl⟩ := f
    obtain ⟨_,e⟩ := l p
    obtain ⟨_,f⟩ := r q
    exact ⟨_,.join (embL e) (embR f)⟩

theorem includeLate (f : Late (PolygonMesh.aligned s i P) n x) : Late (sums s i P) n x := by
  obtain ⟨u,h,rfl⟩ := (PolygonMesh.chords P s i n x).mp f
  obtain ⟨_,g⟩ := aligned h
  exact ⟨n,Nat.le_refl _,_,u,g,rfl⟩

theorem necessity (h : Ready (sums s i P)) :
    Ready (PolygonMesh.aligned s i P) ∧ NamedGraph.Agree (PolygonMesh.aligned s i P) (sums s i P) := by
  have l := supply h.1
  obtain ⟨g,f⟩ := SeamSpike.squeeze l h.2 (fun _ _ e => ⟨_,includeLate e,rfl⟩)
  exact ⟨⟨l,g⟩,f⟩

theorem criterion (d : Bounded B') (permit : Permits s i B' P) :
    Ready (sums s i P) ↔ Ready (PolygonMesh.aligned s i P) :=
  ⟨fun h => (necessity h).1,fun h => (PolygonChord.identify h d permit).1⟩

#print axioms tangent
#print axioms reuse
#print axioms alignedSupply
#print axioms supply
#print axioms embL
#print axioms embR
#print axioms edge
#print axioms lower
#print axioms aligned
#print axioms includeLate
#print axioms necessity
#print axioms criterion
end ChordReflection
