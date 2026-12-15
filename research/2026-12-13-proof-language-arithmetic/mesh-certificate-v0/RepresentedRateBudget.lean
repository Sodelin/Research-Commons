import TiledRateBudget
set_option autoImplicit false
namespace RepresentedRateBudget
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (area)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply Cauchy Family Below Late Sep lower_cutoff)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (Near)
open AdjacentSplice (Same)
open CutHost (Point)
open RealWindow (readings Span)
open NamedWindowTransfer (restrict projected)
open NamedCompletedSeams (completed Anchor)
open PiecewiseMesh (pair assemble)
open MixedMesh (stage)
variable {G H : Graph} {a b M : Value} {X Y : Point}

def weight (M a b : Value) (X Y : Point) : Family :=
  JointTailTransfer.paired (fun x y=>area x y M) (restrict a b X) (restrict a b Y)

private theorem same_area (x y M : Value) :
    Same (area x y M) (RealLinear.mul (add y (neg x)) M) := by
  have p : AdjacentSplice.delta y x=y.v*x.d+(-x.v)*y.d := by
    unfold AdjacentSplice.delta
    rw [Int.sub_eq_add_neg,timesComm (-x.v),timesNeg,timesComm y.d x.v]
  change (AdjacentSplice.delta y x*M.v)*((y.d*x.d)*M.d)=
    ((y.v*x.d+(-x.v)*y.d)*M.v)*((y.d*x.d)*M.d)
  rw [p]

private theorem add_close {k : Int} {x y u v : Value}
    (p : Near (2*k) x y) (q : Near (2*k) u v) : Near k (add x u) (add y v) := by
  have s {x y u v : Value} (e : ¬Sep (2*k) x y) (f : ¬Sep (2*k) u v) :
      ¬Sep k (add x u) (add y v) := by
    intro b
    cases RelationalTail.split b (add y u) with
    | inl h => exact e ((FamilyFTC.shiftSep _ _ _ _).mp h)
    | inr h =>
      rw [Spike.Stack.symV y u,Spike.Stack.symV y v] at h
      exact f ((FamilyFTC.shiftSep _ _ _ _).mp h)
  exact ⟨s p.1 q.1,s p.2 q.2⟩

theorem weight_cauchy : Cauchy (weight M a b X Y) := by
  intro j hj
  obtain ⟨m,e⟩ := FiniteScalarModulus.scalar M j hj
  let k := Int.ofNat m+1
  have h := mulPos (positive 1) (positive m)
  obtain ⟨i,f⟩ := (RealGrid.ready X).2 (2*k) h
  obtain ⟨r,g⟩ := (RealGrid.ready Y).2 (2*k) h
  refine ⟨i+r,?_⟩
  intro v w p q
  obtain ⟨x,y,l,t,rfl⟩ := JointTailTransfer.unpack p
  obtain ⟨u,z,l',t',rfl⟩ := JointTailTransfer.unpack q
  have lx := lower_cutoff (Nat.le_add_right i r) (projected l)
  have lu := lower_cutoff (Nat.le_add_right i r) (projected l')
  have ly := lower_cutoff (Nat.le_add_left r i) (projected t)
  have lz := lower_cutoff (Nat.le_add_left r i) (projected t')
  have near := e _ _ (add_close ⟨g z y lz ly,g y z ly lz⟩
    ⟨fun b=>f x u lx lu (OrientedCut.reflected.mp b),
      fun b=>f u x lu lx (OrientedCut.reflected.mp b)⟩)
  exact fun b=>near.2 (GaugeReplay.carrySep (same_area u z M) (same_area x y M) b)

private theorem often_below {L R : Family} (c : Cauchy L) (d : Cauchy R)
    (w : ∀ n j, 0<j → ∃ x y, Late L n x ∧ Late R n y ∧ ¬Sep j y x) : Below L R := by
  intro j hj
  have t := mulPos (positive 1) hj
  have v := mulPos (positive 1) t
  obtain ⟨n,f⟩ := c _ v
  obtain ⟨m,g⟩ := d _ t
  obtain ⟨a,b,ha,hb,p⟩ := w (n+m) _ v
  refine ⟨n+m,?_⟩
  intro x y hx hy bad
  have u := (RelationalTail.split bad b).resolve_left (g b y (lower_cutoff (Nat.le_add_left _ _) hb)
    (lower_cutoff (Nat.le_add_left _ _) hy))
  exact f x a (lower_cutoff (Nat.le_add_right _ _) hx)
    (lower_cutoff (Nat.le_add_right _ _) ha) ((RelationalTail.split u a).resolve_left p)

private theorem chain {F G H : Family} (s : Supply G) (p : Below F G) (q : Below G H) : Below F H := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  obtain ⟨y,l⟩ := s (i+k)
  refine ⟨i+k,?_⟩
  intro x z hx hz e
  exact (RelationalTail.split e y).elim
    (g y z (lower_cutoff (Nat.le_add_left k i) l) (lower_cutoff (Nat.le_add_left k i) hz))
    (f x y (lower_cutoff (Nat.le_add_right i k) hx) (lower_cutoff (Nat.le_add_right i k) l))

def RateOrder (R F G : Family) :=
  Below F (pair G R) ∧ Below G (pair F R)

theorem one_side (g : Integrates G a b) (h : Integrates H a b) (s : Span a b X Y)
    (p : ∀ x y, WindowSlope.le a x → CutAudit.lt x y → WindowSlope.le y b →
      Below (ordinary G x y) (pair (ordinary H x y) (constant (area x y M)))) :
    Below (readings G a b X Y) (pair (readings H a b X Y) (weight M a b X Y)) := by
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have d := (OrdinaryTag.supply.mp g.1).2
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply d s
  have sW : Supply (weight M a b X Y) := JointTailTransfer.supply sx sy
  have cW : Cauchy (weight M a b X Y) := weight_cauchy
  have q : Below (completed a b X Y (ordinary G)) (pair (completed a b X Y (ordinary H)) (weight M a b X Y)) := by
    apply often_below (NamedCompletedSeams.cauchy g eg sg s)
      (PiecewiseMesh.close (NamedCompletedSeams.cauchy h eh sh s) cW)
    intro n j hj
    obtain ⟨x,y,_,_,ax,xy,yb,l,r,_,_⟩ := RealWindow.edges d s n
    have xx := NamedWindowTransfer.from_late l ⟨ax,Spike.Stack.transV (weak xy) yb⟩
    have yy := NamedWindowTransfer.from_late r ⟨Spike.Stack.transV ax (weak xy),yb⟩
    obtain ⟨m,e⟩ := p x y ax xy yb j hj
    have G' := (IntrinsicNamedAddition.restrict g ax xy yb).1
    have H' := (IntrinsicNamedAddition.restrict h ax xy yb).1
    obtain ⟨i,f⟩ := MixedCriterion.law G'.2 (stage n) (positive n)
    obtain ⟨k,g⟩ := MixedCriterion.law H'.2 (stage n) (positive n)
    obtain ⟨u,lu⟩ := G'.1 ((i+k)+m)
    obtain ⟨v,lv⟩ := H'.1 ((i+k)+m)
    have iu := lower_cutoff (Nat.le_trans (Nat.le_add_right i k) (Nat.le_add_right _ m)) lu
    have kv := lower_cutoff (Nat.le_trans (Nat.le_add_left k i) (Nat.le_add_right _ m)) lv
    have mu := lower_cutoff (Nat.le_add_left m (i+k)) lu
    have mv := lower_cutoff (Nat.le_add_left m (i+k)) lv
    have au : Anchor (stage n) (ordinary G x y) u := ⟨i,fun z l=>⟨f z u l iu,f u z iu l⟩⟩
    have av : Anchor (stage n) (ordinary H x y) v := ⟨k,fun z l=>⟨g z v l kv,g v z kv l⟩⟩
    have u' : Late (completed a b X Y (ordinary G)) n u := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,au⟩
    have v' : Late (completed a b X Y (ordinary H)) n v := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,av⟩
    have w' : Late (weight M a b X Y) n (area x y M) := ⟨n,Nat.le_refl _,x,y,xx,yy,rfl⟩
    exact ⟨_,_,u',assemble v' w',e _ _ mu (assemble mv ⟨m,Nat.le_refl _,rfl⟩)⟩
  have s₁ := NamedCompletedSeams.supply g eg sg s
  have s₂ := PiecewiseMesh.supply.mpr ⟨NamedCompletedSeams.supply h eh sh s,sW⟩
  exact chain s₂ (chain s₁ (NamedCompletedSeams.agreement g eg sg s).1 q)
    (TiledRateBudget.pair_below (NamedCompletedSeams.agreement h eh sh s).2 cW)

theorem represented (g : Integrates G a b) (h : Integrates H a b) (s : Span a b X Y)
    (p : TiledRateBudget.HasRate G H M a b) :
    RateOrder (weight M a b X Y) (readings G a b X Y) (readings H a b X Y) :=
  ⟨one_side g h s (fun x y ax xy yb=>(p x y ax xy yb).1),
    one_side h g s (fun x y ax xy yb=>(p x y ax xy yb).2)⟩

theorem tiled (g : Integrates G a b) (h : Integrates H a b) (s : Span a b X Y)
    (p : TiledRateBudget.Tiles G H M a b) :
    RateOrder (weight M a b X Y) (readings G a b X Y) (readings H a b X Y) :=
  represented g h s (TiledRateBudget.rate g h p (refl _) (refl _))

#print axioms weight_cauchy
#print axioms one_side
#print axioms represented
#print axioms tiled
end RepresentedRateBudget
