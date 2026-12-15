import NamedQuotient
set_option autoImplicit false
namespace NamedJointQuotient
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Late Cauchy lower_cutoff)
open NamedGraph (constant Agree)
open NamedContinuity (Center clip reverse join)
open MetricChart (Close)
open MovingWindow (Near)
open JointTailTransfer (paired EventuallyIn)
open FiniteHornerModulus (eval)
open RationalProgram (Away)
variable {a b x y : Value} {X Y U V : Family} {n k : Int}
def pin (a b : Value) (X : Family) := NamedQuotient.name a b (fun x=>x) X

theorem supply (ab : le a b) (cx : Center a b X) : Supply (pin a b X) :=
  NamedQuotient.supply ab cx _

private theorem castLe {i j : Nat} (p : i≤j) : Int.ofNat i≤Int.ofNat j := by
  induction p with
  | refl => exact refl _
  | @step j _ ih =>
    have t := orderJoin ih (weak (show (0:Int)<1 from positive 0))
    rw [Int.add_zero] at t
    exact t

private theorem extract {i : Nat} (u : Late (pin a b X) i x) :
    ∃ z, InWindow z a b ∧ Close (Int.ofNat i+1) X (constant z) ∧ x=z := by
  obtain ⟨r,p,z,h,k,e⟩ := u
  exact ⟨z,h,clip (positive i) (orderJoin (castLe p) (refl _)) k,e⟩

private theorem values {k : Int} (h : Close k (constant x) (constant y)) : Near k x y := by
  obtain ⟨i,v⟩ := h
  exact v _ _ ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩


theorem in_window : EventuallyIn (pin a b X) a b := by
  refine ⟨0,?_⟩
  intro z p
  obtain ⟨u,h,_,rfl⟩ := extract p
  exact h

theorem close (sx : Supply X) (cx : Cauchy X) (hk : 0<k) : Close k X (pin a b X) := by
  have h2 : 0<2*k := mulPos (show (0:Int)<2 from positive 1) hk
  obtain ⟨j,e⟩ := oneRep h2
  change 2*k=Int.ofNat j+1 at e
  obtain ⟨i,p⟩ := NamedContinuity.close_of_agree (show Agree X X from ⟨cx,cx⟩) h2
  refine ⟨i+j,?_⟩
  intro u v hu hv
  obtain ⟨z,h,w,rfl⟩ := extract (lower_cutoff (Nat.le_add_left j i) hv)
  rw [←e] at w
  obtain ⟨l,f⟩ := w
  obtain ⟨t,ht⟩ := sx (i+l)
  have s := p u t (lower_cutoff (Nat.le_add_right i j) hu) (lower_cutoff (Nat.le_add_right i l) ht)
  have r := f t v (lower_cutoff (Nat.le_add_left l i) ht) ⟨l,Nat.le_refl _,rfl⟩
  exact TubeAtlas.near_join s r

theorem agreement (sx : Supply X) (cx : Cauchy X) : Agree X (pin a b X) := by
  constructor <;> intro j hj <;> obtain ⟨i,p⟩ := close (a:=a) (b:=b) sx cx hj
  · exact ⟨i,fun x y hx hy => (p x y hx hy).2⟩
  exact ⟨i,fun y x hy hx => (p x y hx hy).1⟩

theorem pin_congr (sx : Supply X) (sy : Supply Y) (cx : Cauchy X) (cy : Cauchy Y) (e : Agree X Y) :
    Agree (pin a b X) (pin a b Y) := by
  have cl (j : Int) (hj : 0<j) : Close j (pin a b X) (pin a b Y) := by
    have h2 : 0<2*j := mulPos (show (0:Int)<2 from positive 1) hj
    have h4 : 0<2*(2*j) := mulPos (show (0:Int)<2 from positive 1) h2
    exact join sx (reverse (close sx cx h2))
      (join sy (NamedContinuity.close_of_agree e h4) (close sy cy h4))
  constructor <;> intro j hj <;> obtain ⟨i,p⟩ := cl j hj
  · exact ⟨i,fun x y hx hy => (p x y hx hy).2⟩
  exact ⟨i,fun y x hy hx => (p x y hx hy).1⟩

def divided (a b : Value) (cs ds : List Value) (X Y : Family) : Family :=
  paired (QuotientPacket.divided cs ds) (pin a b X) (pin a b Y)

theorem congr (cs ds : List Value) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds))
    (cx : Center a b X) (cy : Center a b Y) (cu : Center a b U) (cv : Center a b V)
    (xu : Agree X U) (yv : Agree Y V) :
    Agree (divided a b cs ds X Y) (divided a b cs ds U V) :=
  JointTailTransfer.quotient cs ds hn h in_window in_window in_window in_window
    (pin_congr cx.1 cu.1 cx.2.1 cu.2.1 xu) (pin_congr cy.1 cv.1 cy.2.1 cv.2.1 yv)

theorem completion (cs ds : List Value) (ab : le a b) (hn : 0<n)
    (h : ∀ z, InWindow z a b → Away n (eval z ds)) (cx : Center a b X) (cy : Center a b Y) :
    Supply (divided a b cs ds X Y) ∧ Cauchy (divided a b cs ds X Y) :=
  ⟨JointTailTransfer.supply (supply ab cx) (supply ab cy),
   (congr cs ds hn h cx cy cx cy ⟨cx.2.1,cx.2.1⟩ ⟨cy.2.1,cy.2.1⟩).1⟩

theorem agrees_raw (cs ds : List Value) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds))
    (cx : Center a b X) (cy : Center a b Y) (xw : EventuallyIn X a b) (yw : EventuallyIn Y a b) :
    Agree (paired (QuotientPacket.divided cs ds) X Y) (divided a b cs ds X Y) :=
  JointTailTransfer.quotient cs ds hn h xw yw in_window in_window
    (agreement cx.1 cx.2.1) (agreement cy.1 cy.2.1)

theorem checked (cs ds : List Value) (ab : le a b) {s : RationalProgram.Tree}
    (ok : RationalProgram.verify a b s (.recip n (QuotientPacket.expression ds)) = true)
    (cx : Center a b X) (cy : Center a b Y) :
    Supply (divided a b cs ds X Y) ∧ Cauchy (divided a b cs ds X Y) := by
  obtain ⟨_,hn,h⟩ := RationalProgram.sound ok
  apply completion cs ds ab hn ?_ cx cy
  intro z hz
  rw [←QuotientPacket.expression_eval]
  exact h z hz

#print axioms supply
#print axioms in_window
#print axioms agreement
#print axioms pin_congr
#print axioms congr
#print axioms completion
#print axioms agrees_raw
#print axioms checked
end NamedJointQuotient
