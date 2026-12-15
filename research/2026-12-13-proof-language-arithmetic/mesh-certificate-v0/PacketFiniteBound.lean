import PacketDiagonalControl
set_option autoImplicit false
namespace PacketFiniteBound
open NamedGraph (Agree)
open ModulusZone (Value)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open MovingWindow (atom Near)
open FiniteIntervalBounds (Bounded bounded_add)
open FiniteScalarModulus (major major_bounds)
open WindowOscillation (InWindow)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
variable {a b x y : Value} {M N : Int}

private theorem trans {z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)


theorem weaken (e : M≤N) (h : Bounded M x) : Bounded N x := by
  have l : le (atom (-N)) (atom (-M)) := rightScale (positive 0) (negOrder e)
  have r : le (atom M) (atom N) := rightScale (positive 0) e
  exact ⟨trans l h.1,trans h.2 r⟩

def total (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n+1 => total f n + f n

theorem roster (f : Nat → Int) (hf : ∀ i, 0<f i) (n : Nat) :
    0<total f n ∧ ∀ i, i<n → f i≤total f n := by
  induction n with
  | zero => exact ⟨positive 0,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    have h := FiniteModulusSum.int_sum _ _ ih.1 (hf n)
    refine ⟨tri ih.1 h.1,?_⟩
    intro i p
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with
    | inl e => exact e ▸ h.2
    | inr e => exact tri (ih.2 i e) h.1

theorem joint (p : WindowPacket.Packet a b) (ab : le a b) :
    ∃ M : Int, 0<M ∧ ∀ x y, InWindow x a b → InWindow y a b → Bounded M (p.sec x y) := by
  obtain ⟨n,em⟩ := p.modulus 1 (positive 0)
  obtain ⟨N,T,R,h⟩ := FiniteUniformCover.uniform_cover ab n
  let f := fun i j => major (p.sec (T i) (T j))
  let g := fun i => total (f i) N
  have L := fun i => roster (f i) (fun j => (major_bounds (p.sec (T i) (T j))).1) N
  have J := roster g (fun i => (L i).1) N
  have j1 := FiniteModulusSum.int_sum _ _ J.1 (show (0:Int)<1 from positive 0)
  refine ⟨total g N+1,tri J.1 j1.1,?_⟩
  intro x y hx hy
  obtain ⟨i,hi,ai,ib,_,px,qx⟩ := h x hx.1 hx.2
  obtain ⟨j,hj,aj,jb,_,py,qy⟩ := h y hy.1 hy.2
  have q := em (T i) (T j) x y ⟨ai,ib⟩ ⟨aj,jb⟩ hx hy ⟨qx.1,px.1⟩ ⟨qy.1,py.1⟩
  exact PacketDiagonalControl.near_bound (weaken (tri ((L i).2 j hj) (J.2 i hi)) (major_bounds _).2) ⟨q.2,q.1⟩

theorem diagonal (p : WindowPacket.Packet a b) (ab : le a b) :
    ∃ M : Int, 0<M ∧ ∀ x, InWindow x a b → Bounded M (p.sec x x) := by
  obtain ⟨M,hM,e⟩ := joint p ab
  exact ⟨M,hM,fun x hx => e x x hx hx⟩

#print axioms weaken
#print axioms roster
#print axioms joint
#print axioms diagonal

theorem exact {X Y : CutHost.Point} (p : WindowPacket.Packet a b) (s : RealWindow.Span a b X Y) :
    Agree (RealWindow.readings (WindowPacket.G p) a b X Y)
      (PrimitiveIncrement.difference (NamedQuotient.name a b p.val (RealGrid.guess Y))
        (NamedQuotient.name a b p.val (RealGrid.guess X))) := by
  have d : RationalDensity.Dense (WindowPacket.G p) a b :=
    fun t u v l r ut tv => ⟨t,_,l,r,ut,tv,rfl⟩
  obtain ⟨x,y,_,_,ax,xy,yb,_,_,_,_⟩ := RealWindow.edges d s 0
  obtain ⟨M,hM,h⟩ := diagonal p (trans ax (trans (weak xy) yb))
  exact PacketDiagonalControl.exact p hM h s

#print axioms exact
end PacketFiniteBound
