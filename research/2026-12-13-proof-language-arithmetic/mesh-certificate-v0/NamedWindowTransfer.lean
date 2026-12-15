import NamedJointQuotient
import RealWindow
import PacketMeshExact
set_option autoImplicit false
namespace NamedWindowTransfer
open ModulusZone (Value)
open CutHost (Point)
open RealGrid (guess)
open RationalDensity (Graph Dense)
open FreeSeam (Block)
open WindowOscillation (InWindow)
open WindowSlope (le)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Late Cauchy lower_cutoff)
open MovingWindow (Near)
open NamedGraph (Agree)
open MetricChart (Close)
open JointTailTransfer (paired EventuallyIn)
open RealWindow (Span readings)
variable {x y : Value}
variable {a b : Value} {X Y : Point} {G : Graph} {F : Value → Value → Value}

private theorem trans {z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

private theorem castLe {i j : Nat} (p : i≤j) : Int.ofNat i≤Int.ofNat j := by
  induction p with
  | refl => exact refl _
  | @step j _ ih =>
    have t := orderJoin ih (weak (show (0:Int)<1 from positive 0))
    rw [Int.add_zero] at t
    exact t

def restrict (a b : Value) (X : Point) : Family :=
  fun i v => guess X i v ∧ InWindow v a b

theorem projected {i : Nat} {v : Value} (h : Late (restrict a b X) i v) : Late (guess X) i v := by
  obtain ⟨r,p,g,_⟩ := h
  exact ⟨r,p,g⟩

theorem in_window : EventuallyIn (restrict a b X) a b := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,h⟩
  exact h

theorem from_late {i : Nat} {v : Value} (h : Late (guess X) i v) (w : InWindow v a b) :
    Late (restrict a b X) i v := by
  obtain ⟨r,p,g⟩ := h
  exact ⟨r,p,g,w⟩

theorem restricted_supply (d : Dense G a b) (s : Span a b X Y) :
    Supply (restrict a b X) ∧ Supply (restrict a b Y) := by
  have h (i : Nat) : ∃ x y, Late (restrict a b X) i x ∧ Late (restrict a b Y) i y := by
    obtain ⟨x,y,_,_,ax,xy,yb,p,q,_,_⟩ := RealWindow.edges d s i
    exact ⟨x,y,from_late p ⟨ax,trans (weak xy) yb⟩,
      from_late q ⟨trans ax (weak xy),yb⟩⟩
  exact ⟨fun i => let ⟨x,_,p,_⟩ := h i; ⟨x,p⟩,fun i => let ⟨_,y,_,q⟩ := h i; ⟨y,q⟩⟩

theorem restricted_agree : Agree (guess X) (restrict a b X) := by
  have c := (RealGrid.ready X).2
  constructor <;> intro k hk <;> obtain ⟨i,p⟩ := c k hk
  · exact ⟨i,fun x y hx hy => p x y hx (projected hy)⟩
  exact ⟨i,fun x y hx hy => p x y (projected hx) hy⟩

def UniformBlock (G : Graph) (a b : Value) (F : Value → Value → Value) :=
  ∀ j : Int, 0<j → ∃ i : Nat, ∀ r : Nat, i≤r → ∀ x y v,
    InWindow x a b → InWindow y a b → Block G a b (stage r) x y v → Near j v (F x y)

theorem transfer (d : Dense G a b) (s : Span a b X Y)
    (f : UniformBlock G a b F)
    (cr : Cauchy (paired F (restrict a b X) (restrict a b Y))) :
    Agree (readings G a b X Y) (paired F (restrict a b X) (restrict a b Y)) := by
  have close (j : Int) (hj : 0<j) : Close j (readings G a b X Y) (paired F (restrict a b X) (restrict a b Y)) := by
    have h2 : 0<2*j := mulPos (show (0:Int)<2 from positive 1) hj
    have h4 : 0<2*(2*j) := mulPos (show (0:Int)<2 from positive 1) h2
    obtain ⟨i,p⟩ := f _ h4
    obtain ⟨m,em⟩ := oneRep h2
    change 2*j=stage m at em
    obtain ⟨l,t⟩ := NamedContinuity.close_of_agree (show Agree _ _ from ⟨cr,cr⟩) h4
    refine ⟨i+(m+l),?_⟩
    rintro v w ⟨r,rr,T,tr,z,tube⟩ hw
    obtain ⟨s',sync⟩ := RealGrid.synchronize tr (positive r) z
    obtain ⟨x,y,_,_,ax,xy,yb,p',q',_,_⟩ := RealWindow.edges d s (s'+l)
    obtain ⟨u,hu,block⟩ := sync x y (lower_cutoff (Nat.le_add_right s' l) p')
      (lower_cutoff (Nat.le_add_right s' l) q')
    have hx : InWindow x a b := ⟨ax,trans (weak xy) yb⟩
    have hy : InWindow y a b := ⟨trans ax (weak xy),yb⟩
    have hF : Late (paired F (restrict a b X) (restrict a b Y)) l (F x y) :=
      ⟨l,Nat.le_refl _,x,y,from_late (lower_cutoff (Nat.le_add_left l s') p') hx,
        from_late (lower_cutoff (Nat.le_add_left l s') q') hy,rfl⟩
    have h1 := p r (Nat.le_trans (Nat.le_add_right i (m+l)) rr) x y u hx hy block
    have h3 := t _ _ hF (lower_cutoff (Nat.le_trans (Nat.le_add_left l m) (Nat.le_add_left (m+l) i)) hw)
    have hmr : m≤r := Nat.le_trans (Nat.le_add_right m l) (Nat.le_trans (Nat.le_add_left (m+l) i) rr)
    have hstage : stage m≤stage r := orderJoin (castLe hmr) (refl _)
    have h0 := FiniteModulusSum.monotone h2 (em ▸ hstage) (tube u hu)
    exact TubeAtlas.near_join h0 (TubeAtlas.near_join h1 h3)
  constructor <;> intro j hj <;> obtain ⟨i,p⟩ := close j hj
  · exact ⟨i,fun x y hx hy => (p x y hx hy).2⟩
  exact ⟨i,fun y x hy hx => (p x y hx hy).1⟩

#print axioms restricted_supply
#print axioms restricted_agree
#print axioms transfer

open EndpointMotion (add)
open OrientedCut (neg)
open FiniteQuotientModulus (Control)
open RationalProgram (Away)
open FiniteHornerModulus (eval)
variable {n : Int}

def increment (cs ds : List Value) (x y : Value) :=
  add (QuotientPacket.val cs ds y) (neg (QuotientPacket.val cs ds x))

theorem increment_mod (cs ds : List Value) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds)) :
    ∀ j, 0<j → ∃ i : Nat, WindowPacket.Mod (increment cs ds) a b j (stage i) := by
  have p := NamedQuotient.control cs ds hn h
  intro j hj
  obtain ⟨k,hk,f⟩ := (p.flip.sum p.reflect).near j hj
  obtain ⟨i,e⟩ := oneRep hk
  change k=stage i at e
  exact ⟨i,e ▸ f⟩

theorem quotient_transfer (cs ds : List Value) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds))
    (d : Dense G a b) (s : Span a b X Y) (f : UniformBlock G a b (increment cs ds)) :
    Agree (readings G a b X Y)
      (paired (increment cs ds) (NamedJointQuotient.pin a b (guess X)) (NamedJointQuotient.pin a b (guess Y))) := by
  have md := increment_mod cs ds hn h
  have c (Z : Point) : Agree (restrict a b Z) (restrict a b Z) := by
    have cZ := (RealGrid.ready Z).2
    have t : Cauchy (restrict a b Z) := by
      intro j hj
      obtain ⟨i,e⟩ := cZ j hj
      exact ⟨i,fun x y hx hy => e x y (projected hx) (projected hy)⟩
    exact ⟨t,t⟩
  have cp (Z : Point) : Agree (restrict a b Z) (NamedJointQuotient.pin a b (guess Z)) := by
    have e := restricted_agree (X:=Z) (a:=a) (b:=b)
    have r := RealGrid.ready Z
    exact NamedGraph.trans r.1 ⟨e.2,e.1⟩ (NamedJointQuotient.agreement r.1 r.2)
  have m := JointTailTransfer.congr md in_window in_window in_window in_window (c X) (c Y)
  have q := transfer d s f m.1
  have h' := JointTailTransfer.congr md in_window in_window NamedJointQuotient.in_window
    NamedJointQuotient.in_window (cp X) (cp Y)
  exact NamedGraph.trans (JointTailTransfer.supply (restricted_supply d s).1 (restricted_supply d s).2) q h'

#print axioms increment_mod
#print axioms quotient_transfer

theorem difference_agree (cs ds : List Value)
    (c : Cauchy (paired (increment cs ds) (NamedJointQuotient.pin a b (guess X))
      (NamedJointQuotient.pin a b (guess Y)))) :
    Agree (paired (increment cs ds) (NamedJointQuotient.pin a b (guess X)) (NamedJointQuotient.pin a b (guess Y)))
      (PrimitiveIncrement.difference (NamedQuotient.name a b (QuotientPacket.val cs ds) (guess Y))
        (NamedQuotient.name a b (QuotientPacket.val cs ds) (guess X))) := by
  have iff_at {i : Nat} {z : Value} :
      Late (paired (increment cs ds) (NamedJointQuotient.pin a b (guess X)) (NamedJointQuotient.pin a b (guess Y))) i z ↔
      Late (PrimitiveIncrement.difference (NamedQuotient.name a b (QuotientPacket.val cs ds) (guess Y))
        (NamedQuotient.name a b (QuotientPacket.val cs ds) (guess X))) i z := by
    constructor
    · intro e
      obtain ⟨x,y,⟨l,hl,p,hp,q,e⟩,⟨m,hm,r,hr,t,f⟩,g⟩ := JointTailTransfer.unpack e
      subst x y
      exact PrimitiveIncrement.late.mpr ⟨_,_,⟨m,hm,r,hr,t,rfl⟩,⟨l,hl,p,hp,q,rfl⟩,g⟩
    intro e
    obtain ⟨_,_,⟨m,hm,r,hr,t,rfl⟩,⟨l,hl,p,hp,q,rfl⟩,rfl⟩ := PrimitiveIncrement.late.mp e
    exact ⟨i,Nat.le_refl _,p,r,⟨l,hl,p,hp,q,rfl⟩,⟨m,hm,r,hr,t,rfl⟩,rfl⟩
  constructor <;> intro j hj <;> obtain ⟨i,p⟩ := c j hj
  · exact ⟨i,fun x y hx hy => p x y hx (iff_at.mpr hy)⟩
  exact ⟨i,fun x y hx hy => p x y (iff_at.mpr hx) hy⟩

#print axioms difference_agree

theorem completed_quotient (cs ds : List Value) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds))
    (s : Span a b X Y) :
    Agree (readings (QuotientPacket.slope cs ds) a b X Y)
      (PrimitiveIncrement.difference (NamedQuotient.name a b (QuotientPacket.val cs ds) (guess Y))
        (NamedQuotient.name a b (QuotientPacket.val cs ds) (guess X))) := by
  let G := QuotientPacket.slope cs ds
  have d : Dense G a b := fun t p q ht hq pt tq => ⟨t,_,ht,hq,pt,tq,rfl⟩
  have f : UniformBlock G a b (increment cs ds) := by
    intro j hj
    obtain ⟨e,he,r⟩ := PacketMeshExact.uniform (QuotientPacket.packet cs ds hn h) j hj
    obtain ⟨i,ei⟩ := oneRep he
    change e=stage i at ei
    refine ⟨i,?_⟩
    intro l hl x y v hx hy w
    have bnd : stage i ≤ stage l := orderJoin (castLe hl) (refl _)
    exact r _ (ei.symm ▸ bnd) x y v hx.1 hy.2 w
  have g := quotient_transfer cs ds hn h d s f
  have c (Z : Point) : Cauchy (NamedJointQuotient.pin a b (guess Z)) := by
    have r := RealGrid.ready Z
    exact (NamedJointQuotient.pin_congr r.1 r.1 r.2 r.2 ⟨r.2,r.2⟩).1
  apply NamedGraph.trans ?_ g
    (difference_agree cs ds ((JointTailTransfer.congr (increment_mod cs ds hn h)
      NamedJointQuotient.in_window NamedJointQuotient.in_window NamedJointQuotient.in_window
      NamedJointQuotient.in_window ⟨c X,c X⟩ ⟨c Y,c Y⟩).1))
  have ab : le a b := by
    obtain ⟨x,y,_,_,ax,xy,yb,_,_,_,_⟩ := RealWindow.edges d s 0
    exact trans ax (trans (weak xy) yb)
  have cx : NamedContinuity.Center a b (guess X) :=
    ⟨(RealGrid.ready X).1,(RealGrid.ready X).2,fun q hq => RealGrid.lower (s.1 q hq),
      fun q hq => RealGrid.upper (CutHost.right.mp (CutHost.trans s.2.1 (CutHost.right.mpr (s.2.2 q hq))))⟩
  have cy : NamedContinuity.Center a b (guess Y) :=
    ⟨(RealGrid.ready Y).1,(RealGrid.ready Y).2,
      fun q hq => RealGrid.lower (CutHost.left.mp (CutHost.trans (CutHost.left.mpr (s.1 q hq)) s.2.1)),
      fun q hq => RealGrid.upper (s.2.2 q hq)⟩
  exact JointTailTransfer.supply (NamedJointQuotient.supply ab cx) (NamedJointQuotient.supply ab cy)

#print axioms completed_quotient
end NamedWindowTransfer
