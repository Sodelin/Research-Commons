import NamedWindowTransfer
set_option autoImplicit false
namespace CompletedPacket
open ModulusZone (Value)
open CutHost (Point)
open RealGrid (guess)
open RationalDensity (Graph Dense)
open WindowSlope (le)
open WindowOscillation (InWindow)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Late Cauchy)
open NamedGraph (Agree)
open JointTailTransfer (paired)
open RealWindow (Span readings)
open NamedWindowTransfer (restrict in_window projected transfer UniformBlock restricted_agree restricted_supply)
variable {a b x y : Value} {X Y : Point} {G : Graph}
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

open EndpointMotion (add)
open OrientedCut (neg)
open FiniteQuotientModulus (Control)
open RationalProgram (Away)
open FiniteHornerModulus (eval)
variable {n : Int}

def increment (P : Value → Value) (x y : Value) := add (P y) (neg (P x))

def ValueMod (P : Value → Value) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ i : Int, 0<i ∧ ∀ x y, InWindow x a b → InWindow y a b → MovingWindow.Near i x y →
    MovingWindow.Near j (P x) (P y)

theorem value_mod {P : Value → Value} (h : NamedQuotient.Controlled P a b) : ValueMod P a b := by
  intro j hj
  obtain ⟨i,hi,m⟩ := h.near j hj
  exact ⟨i,hi,fun x y hx hy w => m x x y y hx hx hy hy w w⟩

theorem increment_mod {P : Value → Value} (p : ValueMod P a b) :
    ∀ j, 0<j → ∃ i : Nat, WindowPacket.Mod (increment P) a b j (stage i) := by
  intro j hj
  obtain ⟨k,hk,f⟩ := p (2*j) (mulPos (show (0:Int)<2 from positive 1) hj)
  have ff : WindowPacket.Mod (increment P) a b j k := by
    intro x y u v hx hy hu hv a b
    have l := f y v hy hv b
    have r := f x u hx hu a
    exact ⟨CircleCompletion.joinNear l.1 (fun e => r.2 (OrientedCut.reflected.mp e)),
      CircleCompletion.joinNear l.2 (fun e => r.1 (OrientedCut.reflected.mp e))⟩
  obtain ⟨i,e⟩ := oneRep hk
  change k=stage i at e
  exact ⟨i,e ▸ ff⟩

theorem packet_transfer {P : Value → Value} (cP : ValueMod P a b)
    (d : Dense G a b) (s : Span a b X Y) (f : UniformBlock G a b (increment P)) :
    Agree (readings G a b X Y)
      (paired (increment P) (NamedJointQuotient.pin a b (guess X)) (NamedJointQuotient.pin a b (guess Y))) := by
  have md := increment_mod cP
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

#print axioms value_mod
#print axioms increment_mod
#print axioms packet_transfer

theorem difference_agree (P : Value → Value)
    (c : Cauchy (paired (increment P) (NamedJointQuotient.pin a b (guess X))
      (NamedJointQuotient.pin a b (guess Y)))) :
    Agree (paired (increment P) (NamedJointQuotient.pin a b (guess X)) (NamedJointQuotient.pin a b (guess Y)))
      (PrimitiveIncrement.difference (NamedQuotient.name a b P (guess Y))
        (NamedQuotient.name a b P (guess X))) := by
  have iff_at {i : Nat} {z : Value} :
      Late (paired (increment P) (NamedJointQuotient.pin a b (guess X)) (NamedJointQuotient.pin a b (guess Y))) i z ↔
      Late (PrimitiveIncrement.difference (NamedQuotient.name a b P (guess Y))
        (NamedQuotient.name a b P (guess X))) i z := by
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

theorem completed (p : WindowPacket.Packet a b) (cP : ValueMod p.val a b)
    (s : Span a b X Y) :
    Agree (readings (WindowPacket.G p) a b X Y)
      (PrimitiveIncrement.difference (NamedQuotient.name a b p.val (guess Y))
        (NamedQuotient.name a b p.val (guess X))) := by
  let G := WindowPacket.G p
  have d : Dense G a b := fun t p q ht hq pt tq => ⟨t,_,ht,hq,pt,tq,rfl⟩
  have f : UniformBlock G a b (increment p.val) := by
    intro j hj
    obtain ⟨e,he,r⟩ := PacketMeshExact.uniform p j hj
    obtain ⟨i,ei⟩ := oneRep he
    change e=stage i at ei
    refine ⟨i,?_⟩
    intro l hl x y v hx hy w
    have bnd : stage i ≤ stage l := orderJoin (castLe hl) (refl _)
    exact r _ (ei.symm ▸ bnd) x y v hx.1 hy.2 w
  have g := packet_transfer cP d s f
  have c (Z : Point) : Cauchy (NamedJointQuotient.pin a b (guess Z)) := by
    have r := RealGrid.ready Z
    exact (NamedJointQuotient.pin_congr r.1 r.1 r.2 r.2 ⟨r.2,r.2⟩).1
  apply NamedGraph.trans ?_ g
    (difference_agree p.val ((JointTailTransfer.congr (increment_mod cP)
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

#print axioms completed
end CompletedPacket
