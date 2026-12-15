import JointTailTransfer
set_option autoImplicit false
namespace NamedQuotient
open ModulusZone (Value)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open WindowOscillation (InWindow)
open MovingWindow (Near)
open MetricChart (Close)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (constant Agree)
open NamedContinuity (Center approximate clip reverse join)
open AdjacentSplice (Same)
open FiniteQuotientModulus (Control horner guarded_inverse)
open FiniteHornerModulus (eval)
open QuotientPacket (val primitive)
open RationalProgram (Away)
variable {a b x y : Value} {X Y : Family} {n : Int} {F : Value → Value}

def name (a b : Value) (F : Value → Value) (X : Family) : Family :=
  fun i f => ∃ x, InWindow x a b ∧ Close (Int.ofNat i+1) X (constant x) ∧ f=F x

theorem supply (ab : le a b) (cx : Center a b X) (F : Value → Value) :
    Supply (name a b F X) := by
  intro i
  obtain ⟨x,h,k,q⟩ := approximate ab cx (positive i)
  exact ⟨_,i,Nat.le_refl _,x,⟨h,k⟩,q,rfl⟩

private theorem castLe {i j : Nat} (p : i≤j) : Int.ofNat i≤Int.ofNat j := by
  induction p with
  | refl => exact refl _
  | @step j _ ih =>
    have t := orderJoin ih (weak (show (0:Int)<1 from positive 0))
    rw [Int.add_zero] at t
    exact t

private theorem extract {i : Nat} (u : Late (name a b F X) i x) :
    ∃ z, InWindow z a b ∧ Close (Int.ofNat i+1) X (constant z) ∧ x=F z := by
  obtain ⟨r,p,z,h,k,e⟩ := u
  exact ⟨z,h,clip (positive i) (orderJoin (castLe p) (refl _)) k,e⟩

private theorem values {k : Int} (h : Close k (constant x) (constant y)) : Near k x y := by
  obtain ⟨i,v⟩ := h
  exact v _ _ ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩

def Controlled (F : Value → Value) (a b : Value) := Control (fun x _ => F x) a b

theorem cauchy (c : Controlled F a b) (sx : Supply X) : Cauchy (name a b F X) := by
  intro k hk
  obtain ⟨j,hj,f⟩ := c.near k hk
  obtain ⟨i,e⟩ := oneRep (mulPos (show (0:Int)<2 from positive 1) hj)
  change 2*j=Int.ofNat i+1 at e
  refine ⟨i,?_⟩
  intro x y u v
  obtain ⟨r,hr,p,rfl⟩ := extract u
  obtain ⟨s,hs,q,rfl⟩ := extract v
  rw [←e] at p q
  have h := values (join sx (reverse p) q)
  exact (f r r s s hr hr hs hs h h).2

theorem continuous (c : Controlled F a b) (sx : Supply X)
    (respect : ∀ {x y}, Same x y → Same (F x) (F y)) :
    RateContinuity.Continuous (fun x _ u => Same (F x) u) a b X (name a b F X) := by
  intro k hk
  obtain ⟨j,hj,f⟩ := c.near k hk
  have t := mulPos (show (0:Int)<2 from positive 1) hj
  obtain ⟨i,e⟩ := oneRep t
  change 2*j=Int.ofNat i+1 at e
  refine ⟨_,t,?_⟩
  intro x l r q
  refine ⟨i,?_⟩
  intro u v p h
  obtain ⟨z,hz,pz,rfl⟩ := extract p
  rw [←e] at pz
  have w := values (join sx (reverse pz) q)
  have close := f z z x x hz hz ⟨l,r⟩ ⟨l,r⟩ w w
  obtain ⟨_,_,s,k1,k2⟩ := h
  have eq : Same v (F x) := (AdjacentSplice.same_trans (respect (show Same x s from k1.symm)) k2).symm
  exact ⟨fun e => close.1 (GaugeReplay.carrySep rfl eq e),fun e => close.2 (GaugeReplay.carrySep eq rfl e)⟩

theorem control (cs ds : List Value) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds)) :
    Controlled (val cs ds) a b := (horner cs).product (guarded_inverse ds hn h)

theorem completion (cs ds : List Value) (ab : le a b) (hn : 0<n)
    (h : ∀ z, InWindow z a b → Away n (eval z ds)) (cx : Center a b X) :
    let R := name a b (val cs ds) X
    Supply R ∧ Cauchy R ∧ RateContinuity.Continuous (primitive cs ds) a b X R ∧
    ∀ Y M, Center a b Y → RateContinuity.Continuous (primitive cs ds) a b Y M →
      Agree X Y → Agree R M := by
  have c := control cs ds hn h
  have t := continuous c cx.1 (QuotientPacket.val_same cs ds)
  exact ⟨supply ab cx _,cauchy c cx.1,t,fun _ _ cy u e =>
    NamedContinuity.unique ab (WindowPacket.supplied (QuotientPacket.packet cs ds hn h)) t cy u e⟩

#print axioms supply
#print axioms cauchy
#print axioms continuous
#print axioms control
#print axioms completion

def raw (F : Value → Value) (X : Family) : Family :=
  NamedGraph.image (fun x y => y=F x) X


theorem raw_continuous (c : Controlled F a b) (inW : JointTailTransfer.EventuallyIn X a b)
    (respect : ∀ {x y}, Same x y → Same (F x) (F y)) :
    RateContinuity.Continuous (fun x _ u => Same (F x) u) a b X (raw F X) := by
  obtain ⟨l,t⟩ := inW
  intro k hk
  obtain ⟨j,hj,f⟩ := c.near k hk
  refine ⟨j,hj,?_⟩
  rintro x h g ⟨m,y⟩
  refine ⟨l+m,?_⟩
  rintro _ v ⟨i,p,z,zx,rfl⟩ ⟨_,_,s,k1,k2⟩
  have hz := t z ⟨i,Nat.le_trans (Nat.le_add_right l m) p,zx⟩
  have w := y z x ⟨i,Nat.le_trans (Nat.le_add_left m l) p,zx⟩ ⟨m,Nat.le_refl _,rfl⟩
  have close := f z z x x hz hz ⟨h,g⟩ ⟨h,g⟩ w w
  have eq : Same v (F x) := (AdjacentSplice.same_trans (respect (show Same x s from k1.symm)) k2).symm
  exact ⟨fun e => close.1 (GaugeReplay.carrySep rfl eq e),fun e => close.2 (GaugeReplay.carrySep eq rfl e)⟩

theorem raw_converges (cs ds : List Value) (ab : le a b) (hn : 0<n)
    (h : ∀ z, InWindow z a b → Away n (eval z ds)) (cx : Center a b X)
    (inW : JointTailTransfer.EventuallyIn X a b) :
    let R := raw (val cs ds) X
    Supply R ∧ Cauchy R ∧ Agree (name a b (val cs ds) X) R := by
  obtain ⟨_,_,_,un⟩ := completion cs ds ab hn h cx
  have c := control cs ds hn h
  have t := raw_continuous c inW (QuotientPacket.val_same cs ds)
  have w := WindowPacket.supplied (QuotientPacket.packet cs ds hn h)
  have e : Agree X X := ⟨cx.2.1,cx.2.1⟩
  refine ⟨?_,(NamedContinuity.unique ab w t cx t e).1,un X _ cx t e⟩
  intro i
  obtain ⟨x,r,p,q⟩ := cx.1 i
  exact ⟨_,r,p,x,q,rfl⟩

theorem checked (cs ds : List Value) (ab : le a b) {s : RationalProgram.Tree}
    (ok : RationalProgram.verify a b s (.recip n (QuotientPacket.expression ds)) = true)
    (cx : Center a b X) :
    let R := name a b (val cs ds) X
    Supply R ∧ Cauchy R ∧ RateContinuity.Continuous (primitive cs ds) a b X R ∧
    (JointTailTransfer.EventuallyIn X a b → Supply (raw (val cs ds) X) ∧
      Cauchy (raw (val cs ds) X) ∧ Agree R (raw (val cs ds) X)) := by
  obtain ⟨_,hn,h⟩ := RationalProgram.sound ok
  have g : ∀ z, InWindow z a b → Away n (eval z ds) := by
    intro z hz
    rw [←QuotientPacket.expression_eval]
    exact h z hz
  obtain ⟨sp,ca,ct,_⟩ := completion cs ds ab hn g cx
  exact ⟨sp,ca,ct,raw_converges cs ds ab hn g cx⟩

#print axioms raw_continuous
#print axioms raw_converges
#print axioms checked

def diag (cs ds : List Value) (x : Value) := QuotientPacket.divided cs ds x x

theorem diagonal_control (cs ds : List Value) (hn : 0<n)
    (h : ∀ z, InWindow z a b → Away n (eval z ds)) :
    Controlled (diag cs ds) a b := by
  have iv := guarded_inverse ds hn h
  have t := ((FiniteQuotientModulus.horner_secant cs).product iv).sum
    ((horner cs).flip.product ((FiniteQuotientModulus.horner_secant ds).product ((iv.product iv.flip).reflect)))
  obtain ⟨M,hM,p⟩ := t.bound
  refine ⟨⟨M,hM,fun x _ hx _ => p x x hx hx⟩,?_⟩
  intro j hj
  obtain ⟨i,hi,f⟩ := t.near j hj
  exact ⟨i,hi,fun x _ u _ hx _ hu _ e _ => f x x u u hx hx hu hu e e⟩

theorem diagonal (cs ds : List Value) (ab : le a b) (hn : 0<n)
    (h : ∀ z, InWindow z a b → Away n (eval z ds)) (cx : Center a b X) :
    let R := name a b (diag cs ds) X
    Supply R ∧ Cauchy R ∧ RateContinuity.Continuous (fun x _ u => Same (diag cs ds x) u) a b X R := by
  have c := diagonal_control cs ds hn h
  exact ⟨supply ab cx _,cauchy c cx.1,continuous c cx.1 (fun e => QuotientPacket.divided_same cs ds e e)⟩

#print axioms diagonal_control
#print axioms diagonal
end NamedQuotient
