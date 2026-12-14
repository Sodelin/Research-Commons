import WeightedGauge
import RealLinear
set_option autoImplicit false
namespace FlatGauge
open ModulusZone (Value)
open RelationalTail (Family Supply Late Cauchy Below Sep Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open MovingWindow (atom)
open NamedGraph (constant)
open GaugeLedger (Ledger readings)
open WeightedGauge (Weighted sums)
open CutAudit (lt)
open CompletedGauge (Chart)
variable {a b x y l u : Value} {j k : Int} {F : Family}

def z := atom 0
def half : Value := ⟨1,2,positive 1⟩
def D (_ _ : Value → Prop) (Y : Family) := Y=constant z
def P := RealLinear.P (constant z)

private theorem fixed (x : Value) : Supply (constant x) ∧ Cauchy (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_⟩
  intro k hk
  refine ⟨0,?_⟩
  rintro y w ⟨_,_,a⟩ ⟨_,_,b⟩ h
  change y=x at a
  change w=x at b
  subst y w
  exact noLt (refl _) (RelationalTail.pos hk h)

theorem supply : EndpointTest.Supplied P z half :=
  RealLinear.supplied (fixed z).1

theorem one_leaf (hj : 0<j) :
    ∃ l u, Ledger P D z half j 1 z half l u ∧ 0<u.v := by
  obtain ⟨s,c⟩ := fixed z
  have f := RationalAnchor.strict (F:=constant z) (q:=z)
    (fun n => ⟨z,⟨n,Nat.le_refl _,rfl⟩,rfl⟩) c
  have p : lt (atom (-1)) z := by unfold lt atom z;decide
  have q : lt z (atom 1) := positive 0
  have g := MetricChart.core s c
  have left := (f _).1.mpr p
  have right := (f _).2.mpr q
  obtain ⟨l,u,lo,hi,narrow⟩ := CutMesh.narrow g left right hj
  have h : Chart P D z half j (Lower (constant z)) (Upper (constant z)) (atom (-1)) (atom 1) l u := by
    refine ⟨left,right,narrow,⟨_,rfl,s,c,lo,hi⟩,?_⟩
    intro x y _ _ _ _ nx ny
    have xy : le x y := by
      have a : le x z := order (fun b => nx ((f _).2.mpr b))
      have b : le z y := order (fun b => ny ((f _).1.mpr b))
      have i := scale y.pos a
      have e := scale x.pos b
      apply unscale z.pos
      simp only [slide,timesComm,switch] at i e ⊢
      exact tri i e
    have t : Below (constant x) (constant y) := by
      intro k hk
      refine ⟨0,?_⟩
      rintro v w ⟨_,_,a⟩ ⟨_,_,b⟩ h
      change v=x at a
      change w=y at b
      subst v w
      exact noLt xy (RelationalTail.pos hk h)
    have r := RealLinear.bracket (RealLinear.edge x _) (RealLinear.edge y _)
      (fixed x).1 (fixed y).1 s (fixed x).2 (fixed y).2 c lo hi t
    exact ⟨(CenterTilt.lower r (CenterTilt.edge _ _ _) (CenterTilt.edge _ _ _)).1,
      (CenterTilt.upper r (CenterTilt.edge _ _ _) (CenterTilt.edge _ _ _)).1⟩
  have zh : lt z half := by unfold lt z atom half;decide
  have up : ∀ x, lt half x → Upper (constant z) x := by
    intro x e
    apply (f x).2.mpr
    have i := ltScale x.pos zh
    have t := ltScale z.pos e
    apply ltUnscale half.pos
    simp only [slide,timesComm,switch] at i t ⊢
    exact tri i (weak t)
  refine ⟨_,_,.leaf (refl _) (weak zh) (refl _) ?_ g (fun _ e => (f _).1.mpr e) up h p ?_ ?_ ?_,?_⟩
  · unfold RelationalTail.Sep z half atom;decide
  · unfold lt half atom;decide
  · exact fun t => noLt (refl _) ((f _).2.mp t)
  · exact fun t => noLt (weak zh) ((f _).1.mp t)
  have a := (f _).2.mp hi
  change 0*u.d<u.v*1 at a
  rw [zeroTimes,timesComm,Int.one_mul] at a
  exact mulPos ((gap _ _).mp zh) a

#print axioms supply
#print axioms one_leaf

theorem enclosure (n : Nat) : ∃ r, readings P D z half n r ∧ 0<r.v := by
  have hj := positive n
  obtain ⟨l,u,d,t⟩ := one_leaf hj
  obtain ⟨_,_,f,g⟩ := GaugeLedger.bracket d supply hj
  have small : (Int.ofNat n+1)*AdjacentSplice.delta half z < (Int.ofNat n+1)*(half.d*z.d) := by
    exact ltScale hj (show AdjacentSplice.delta half z < half.d*z.d by
      unfold AdjacentSplice.delta half z atom;decide)
  exact ⟨u,⟨_,1,l,u,hj,positive 0,d,GaugeLedger.small hj hj small g,f,refl _⟩,t⟩

theorem flat (d : Weighted P D a b j k x y l u F) :
    ∀ n w, Late F n w → w.v=0 := by
  induction d with
  | @leaf x y L U p q l u Y _ _ _ _ _ _ _ _ _ _ _ _ e _ _ _ _ =>
    change Y=constant z at e
    subst Y
    rintro _ _ ⟨_,_,r,⟨_,_,h⟩,rfl⟩
    change r=z at h
    subst r
    exact Int.mul_zero _
  | join _ _ left right =>
    rintro _ _ ⟨_,_,x,y,v,w,rfl⟩
    dsimp only [EndpointMotion.add,AdjacentSplice.plus]
    rw [left _ _ v,right _ _ w,zeroTimes,zeroTimes,Int.add_zero]

theorem strict (n : Nat) :
    (∃ y, sums P D z half n y) ∧
    (∀ y, sums P D z half n y → y.v=0) ∧
    (∃ r, readings P D z half n r ∧ ¬sums P D z half n r) := by
  obtain ⟨r,h,t⟩ := enclosure n
  have f : ∀ y, sums P D z half n y → y.v=0 := by
    rintro y ⟨_,_,_,_,_,_,_,d,_,w,_⟩
    exact flat d _ y w
  refine ⟨WeightedGauge.available h,f,_,h,?_⟩
  intro e
  rw [f r e] at t
  exact noLt (refl _) t

#print axioms enclosure
#print axioms flat
#print axioms strict
end FlatGauge
