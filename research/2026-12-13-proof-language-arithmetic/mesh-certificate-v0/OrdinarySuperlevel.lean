import OrdinaryFootprint
set_option autoImplicit false
namespace OrdinarySuperlevel
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le area)
open EndpointMotion (add)
open AdjacentSplice (Same delta same_trans)
open RelationalTail (Cauchy Late Sep)
open OrdinaryTag (Sum ordinary)
open CutShape (IsCut)
open MovingWindow (atom)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
variable {a b : Value} {G : Graph}

def high (G : Graph) (H : Value) (t : Value) := ∃ v,G t v ∧ le H v

private theorem addLe {u v x y : Value} (h : le u x) (q : le v y) :
    le (add u v) (add x y) := by
  have h₁ := scale (mulPos v.pos y.pos) h
  have h₂ := scale (mulPos u.pos x.pos) q
  have i := orderJoin h₁ h₂
  dsimp only [le,add,AdjacentSplice.plus]
  simp only [distribute,distributeLeft,slide,timesComm,switch] at i ⊢
  exact i

private theorem trans {x y z : Value} (h : le x y) (q : le y z) : le x z := by
  have v := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at v
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem sameLe {x y : Value} (h : Same x y) : le x y := by
  unfold le
  rw [show x.v*y.d=y.v*x.d from h]
  exact refl _

private theorem mulAdd (H u v : Value) : Same (mul H (add u v)) (add (mul H u) (mul H v)) := by
  dsimp only [Same,mul,add,AdjacentSplice.plus]
  apply anti <;> simp only [distribute,distributeLeft,slide,timesComm,switch] <;> exact refl _

private theorem markArea (H x y : Value) : Same (mul H (area x y (atom 1))) (area x y H) := by
  dsimp only [Same,mul,area,atom]
  rw [timesComm (delta y x) 1,Int.one_mul,timesComm (y.d*x.d) 1,Int.one_mul,
    timesComm H.v,timesComm H.d]

private theorem areaLe {x y l u : Value} (xy : lt x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have f := scale ((gap _ _).mp xy) lu
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q

private theorem skipArea (H x y : Value) :
    Same (mul H (area x y (atom 0))) (area x y (atom 0)) := by
  dsimp only [Same,mul,area,atom]
  rw [Int.mul_zero,Int.mul_zero,zeroTimes,zeroTimes]

theorem realizes {k : Int} {x y z : Value} (H : Value)
    (zero : ∀ x,G x (atom 0)) (w : OrdinaryFootprint.Foot (high G H) k x y z) :
    ∃ v,Sum G k x y v ∧ le (mul H z) v := by
  induction w with
  | skip p q r s =>
    exact ⟨_,.leaf p q r s (zero _),sameLe (skipArea H _ _)⟩
  | mark p q r s g =>
    obtain ⟨v,m,h⟩ := g
    exact ⟨_,.leaf p q r s m,trans (sameLe (markArea H _ _)) (areaLe p h)⟩
  | join _ _ p q =>
    obtain ⟨_,i,h⟩ := p
    obtain ⟨_,j,e⟩ := q
    exact ⟨_,.join i j,trans (sameLe (mulAdd H _ _)) (addLe h e)⟩

private theorem threshold {j : Int} {H w v : Value} (hj : 0<j) (p : 0<H.v)
    (h : le (mul H w) v) (s : Sep j (atom 0) w) : Sep (j*H.d) (atom 0) v := by
  change (1:Int)*w.d ≤ j*(w.v*1-0*w.d) at s
  rw [Int.one_mul,timesComm w.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero] at s
  have posw : 0<w.v := reflectPos hj (show 0<j*w.v from tri w.pos s)
  have o := rightScale posw (show (1:Int)≤H.v from p)
  rw [Int.one_mul] at o
  have z := tri s (scale hj o)
  have f := scale (mulPos H.pos v.pos) z
  have g := scale (mulPos hj H.pos) h
  change (1:Int)*v.d ≤ (j*H.d)*(v.v*1-0*v.d)
  rw [Int.one_mul,timesComm v.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  apply unscale (mulPos H.pos w.pos)
  dsimp only [le,mul] at g
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem zero_baseline (ab : lt a b) (z : ∀ x,G x (atom 0)) (n : Nat) :
    ∃ v,Late (ordinary G a b) n v ∧ Same v (atom 0) := by
  have s := (OrdinaryTag.supply (G:=OrdinaryDenseEdits.flat (atom 0))).mpr
    ⟨ab,fun t _ _ l r p q=>⟨t,atom 0,l,r,p,q,rfl⟩⟩
  obtain ⟨v,i,l,m⟩ := s n
  have h {x y v : Value} {k : Int} (m : Sum (OrdinaryDenseEdits.flat (atom 0)) k x y v) :
      ∃ u,Sum G k x y u ∧ Same u (atom 0) := by
    induction m with
    | leaf p q r s _ =>
      refine ⟨_,.leaf p q r s (z _),?_⟩
      change delta _ _ * 0 * 1=0*_
      rw [Int.mul_zero,zeroTimes,zeroTimes]
    | join _ _ p q =>
      obtain ⟨_,i,e⟩ := p
      obtain ⟨_,j,d⟩ := q
      exact ⟨_,.join i j,same_trans (GaugeReplay.carryAdd e d) rfl⟩
  obtain ⟨u,g,e⟩ := h m
  exact ⟨u,⟨i,l,g⟩,e⟩

theorem superlevel_vanishes (ab : lt a b) (zero : ∀ x,G x (atom 0))
    (c : Cauchy (ordinary G a b)) (H : Value) (p : 0<H.v) :
    OrdinaryFootprint.Vanishes (high G H) a b := by
  intro j hj
  obtain ⟨n,m⟩ := c (j*H.d) (mulPos hj H.pos)
  obtain ⟨v,l,e⟩ := zero_baseline ab zero n
  refine ⟨n,?_⟩
  intro i r w q s
  obtain ⟨u,g,k⟩ := realizes H zero q
  exact m u v ⟨i,r,g⟩ l (GaugeReplay.carrySep e.symm rfl (threshold hj p k s))

#print axioms realizes
#print axioms superlevel_vanishes
end OrdinarySuperlevel

