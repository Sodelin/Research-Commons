import SimplePole
set_option autoImplicit false
namespace SimplePole
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul)
open SegmentFTC (along weight)
open SegmentMesh (plus)
open PlaneTaylor (pt eq chain Safe check check_iff)
open AdjacentSplice (Same delta)
open OrientedCut (neg)
open RelationalTail (Sep)
open WindowSlope (le area)
open StepMesh (Grid)
open MovingWindow (atom)
open EndpointMotion (add)
variable {x y a b : Value} {c m n k : Int} {u w : Vector}
private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
private theorem zero (x : Int) : 0+x=x := by rw [comm,Int.add_zero]

def mirror (x : Vector) : Vector := (neg x.1,x.2)
def left (c : Int) (x : Value) := shift c (neg x)
def lo (c : Int) := left c (atom 1)
def hi (c : Int) := shift c (atom 1)

theorem plusDelta (c : Int) (x y : Value) : delta (shift c y) (shift c x)=delta y x := by
  dsimp only [delta,shift]
  rw [distributeLeft,distributeLeft,slide,slide c, timesComm y.d x.d,Int.sub_eq_add_neg,
    flipSum,shuffle,PairArithmetic.inverse,zero]
  rfl

theorem minusDelta (c : Int) (x y : Value) : delta (left c x) (left c y)=delta y x := by
  unfold left
  rw [plusDelta]
  dsimp only [delta,OrientedCut.neg]
  rw [nt,nt,Int.sub_eq_add_neg,Int.neg_neg,comm]
  rfl

theorem plusLe (c : Int) (h : le x y) : le (shift c x) (shift c y) := by
  dsimp only [le,shift]
  rw [distributeLeft,distributeLeft,slide,slide c, timesComm x.d y.d]
  exact orderJoin (refl _) h

theorem minusLe (c : Int) (h : le x y) : le (left c y) (left c x) := by
  apply plusLe
  dsimp only [le,OrientedCut.neg]
  rw [nt,nt]
  exact negOrder h

private theorem magNeg (x : Value) : mag (neg x) = mag x := by
  dsimp only [mag,OrientedCut.neg]
  rw [nt,timesNeg,Int.neg_neg]

theorem sameRight (c : Int) (x y : Value) :
    EqV (weight (shift c x) (shift c y) (K x)) (weight x y (K x)) := by
  dsimp only [EqV,Same,weight,area]
  rw [plusDelta]
  exact ⟨rfl,rfl⟩

theorem sameLeft (c : Int) (x y : Value) :
    EqV (weight (left c y) (left c x) (K (neg x))) (mirror (weight x y (K x))) := by
  dsimp only [EqV,Same,weight,area,mirror,OrientedCut.neg]
  rw [minusDelta]
  dsimp only [left,shift,K,PlanarAlgebra.pack]
  rw [show mag ⟨-x.v,x.d,x.pos⟩=mag x from magNeg x]
  dsimp only [OrientedCut.neg]
  rw [timesComm x.d y.d,nt,timesNeg]
  exact ⟨rfl,rfl⟩

def Raw (c m n k : Int) (x y : Value) (u : Vector) :=
  ∃ g : Grid k x y, ∃ r, SegmentMesh.Read (-1) F (offset c m n) (pt m n) (lo c) (hi c) g r ∧ EqV r u
theorem combine {z : Value} (h : Raw c m n k x y u) (j : Raw c m n k y z w) :
    Raw c m n k x z (plus u w) := by
  obtain ⟨_,_,g,e⟩ := h
  obtain ⟨_,_,f,p⟩ := j
  exact ⟨_,_,.join g f,PlaneTaylor.join e p⟩

def Guard (c m n : Int) := ∀ x, le (lo c) x → le x (hi c) →
  Safe (-1) (along (offset c m n) (pt m n) x)

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

theorem build (g : Guard c m n) (hk : 0<k) (xy : le x y) (fine : ¬Sep k x y)
    {t : Value} (l : le (lo c) x) (r : le y (hi c)) (i : le x (shift c t)) (j : le (shift c t) y)
    (e : EqV (weight x y (K t)) u) : Raw c m n k x y u := by
  have d := SegmentMesh.inside (s:=-1) (F:=F) (p:=offset c m n) (v:=pt m n) hk l i j r
    (show F _ (value _) from rfl) (xy:=xy) (j:=fine)
  have q := rotate (g (shift c t) (trans l i) (trans j r)) (frame c m n t)
  exact ⟨_,_,d,chain (SegmentFTC.cell _ _ _ _ _ _) (chain (y:=weight x y (K t))
    ⟨GaugeReplay.carryArea rfl rfl q.1,GaugeReplay.carryArea rfl rfl q.2⟩ e)⟩


private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

theorem flip (u v : Vector) : plus (mirror v) (mirror u) = mirror (plus u v) := by
  dsimp only [plus,mirror]
  rw [sym _ (neg u.1),sym v.2 u.2]
  have z (x y : Value) : add (neg x) (neg y) = neg (add x y) := by
    unfold add AdjacentSplice.plus OrientedCut.neg
    congr 1
    rw [nt,nt,flipSum]
  rw [z]

def quadrature {x y : Value} (g : Grid k x y) : Vector :=
  match g with
  | @Grid.leaf _ x y _ _ => weight x y (K x)
  | Grid.join g h => plus (quadrature g) (quadrature h)

theorem reflectGrid (d : Guard c m n) (hk : 0<k) (g : Grid k x y)
    (ax : le (atom 0) x) (yb : le y (atom 1)) :
    Raw c m n k (left c y) (left c x) (mirror (quadrature g)) ∧
    Raw c m n k (shift c x) (shift c y) (quadrature g) := by
  have mid : left c (atom 0) = shift c (atom 0) := rfl
  have up := plusLe c (show le (atom 0) (atom 1) from weak (positive 0))
  have dn := minusLe c (show le (atom 0) (atom 1) from weak (positive 0))
  rw [mid] at dn
  induction g with
  | @leaf x y xy fine =>
    have l := minusLe c ax
    rw [mid] at l
    have f : ¬Sep k (left c y) (left c x) := by
      intro e
      change y.d*x.d≤k*delta (left c x) (left c y) at e
      rw [minusDelta,timesComm y.d] at e
      exact fine e
    have i : ¬Sep k (shift c x) (shift c y) := by
      intro e
      change x.d*y.d≤k*delta (shift c y) (shift c x) at e
      rw [plusDelta] at e
      exact fine e
    exact ⟨build d hk (minusLe c xy) f (minusLe c yb) (trans l up) (minusLe c xy)
      (refl _) (sameLeft _ _ _),build d hk (plusLe c xy) i (trans dn (plusLe c ax))
      (plusLe c yb) (refl _) (plusLe c xy) (sameRight _ _ _)⟩
  | join g h l r =>
    have p := l ax (trans (StepMesh.ordered h) yb)
    have q := r (trans ax (StepMesh.ordered g)) yb
    exact ⟨flip _ _ ▸ combine q.1 p.1,combine p.2 q.2⟩

#print axioms build
#print axioms reflectGrid
end SimplePole
