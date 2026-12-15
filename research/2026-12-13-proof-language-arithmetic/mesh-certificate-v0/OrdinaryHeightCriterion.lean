import OrdinarySuperlevel
import OrdinaryStripCover
set_option autoImplicit false
namespace OrdinaryHeightCriterion
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le area)
open EndpointMotion (add)
open AdjacentSplice (Same delta same_trans)
open RelationalTail (Cauchy Late Sep Supply)
open OrdinaryTag (Sum ordinary)
open OrdinarySuperlevel (high)
open OrdinaryFootprint (Foot Vanishes)
open MovingWindow (atom Near)
open RealLinear (mul)
open CutAudit (lt)
open CutShape (IsCut)
open SignedOrderCore PairArithmetic
open GaugeLedger (unit)
open Spike.Stack (exchange)
variable {a b x y z l u : Value} {G : Graph}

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


private theorem zero_area (x y : Value) : Same (area x y (atom 0)) (atom 0) := by
  dsimp only [Same,area,atom]
  rw [timesComm _ 0,zeroTimes,zeroTimes,zeroTimes]

private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  have one (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [zeroTimes,Int.add_zero,one,one]

private theorem area_nonneg {x y T : Value} (xy : lt x y) (p : 0≤T.v) :
    le (atom 0) (area x y T) := by
  have n := scale ((gap _ _).mp xy) p
  dsimp only [le,area,atom]
  rw [zeroTimes,timesComm _ 1,Int.one_mul,Int.mul_zero] at *
  exact n

def UpperBound (G : Graph) (M : Int) (a b : Value) :=
  ∀ t v, le a t → le t b → G t v → le v (atom M)

theorem budget {M k : Int} (upper : UpperBound G M a b) (T : Value) (ht : 0≤T.v)
    {v : Value} (m : Sum G k x y v) (ax : le a x) (yb : le y b) :
    ∃ w, Foot (high G T) k x y w ∧ le v (add (area x y T) (mul (atom M) w)) := by
  induction m with
  | @leaf x y t v xy fine xt ty g =>
    by_cases h : T.v*v.d < v.v*T.d
    · have e := markArea (atom M) x y
      have u := areaLe xy (upper t v (trans ax xt) (trans ty yb) g)
      have e' := addLe (area_nonneg xy ht) (show le (area x y (atom M)) _ from refl _)
      rw [Spike.Stack.symV (atom 0)] at e'
      have e'' : le (area x y (atom M)) (add (area x y T) (area x y (atom M))) :=
        GaugeReplay.carryLe (neutral _) rfl e'
      exact ⟨_,.mark xy fine xt ty ⟨v,g,weak h⟩,
        GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl e.symm) (trans u e'')⟩
    have u := areaLe xy (order h)
    have e := same_trans (skipArea (atom M) x y) (zero_area x y)
    exact ⟨_,.skip xy fine xt ty,GaugeReplay.carryLe rfl (same_trans (GaugeReplay.carryAdd rfl e) (neutral _)).symm u⟩
  | join p q l r =>
    obtain ⟨w,f,lf⟩ := l ax (trans (weak (OrdinaryTag.positive_span q)) yb)
    obtain ⟨z,g,rg⟩ := r (trans ax (weak (OrdinaryTag.positive_span p))) yb
    have eq := addLe lf rg
    rw [exchange] at eq
    exact ⟨_,.join f g,GaugeReplay.carryLe rfl (GaugeReplay.carryAdd (GaugeLedger.telescope _ _ _ _)
      (mulAdd _ _ _).symm) eq⟩

private theorem zero_mul (v : Value) : Same (mul (atom 0) v) (atom 0) := by
  dsimp only [Same,mul,atom]
  rw [zeroTimes,zeroTimes,zeroTimes]

theorem low_budget {h j : Int} (hh : 0<h)
    (W : j*delta b a < h*(b.d*a.d)) : ¬Sep j (atom 0) (area a b (unit hh)) := by
  intro s
  dsimp only [RelationalTail.Sep,atom,area,unit] at s
  have u (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [Int.one_mul,u,u,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm (b.d*a.d) h] at s
  exact noLt s W

theorem high_budget {j M : Int} {w : Value}
    (p : ¬Sep (j*M) (atom 0) w) : ¬Sep j (atom 0) (mul (atom M) w) := by
  intro e
  dsimp only [RelationalTail.Sep,atom,mul] at e p
  have u (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [Int.one_mul,Int.one_mul,u,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,←slide] at e
  rw [Int.one_mul,u,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero] at p
  exact p e

theorem no_positive_mass {M : Int} (upper : UpperBound G M a b) (hm : 0<M)
    (small : ∀ T : Value, 0<T.v → Vanishes (high G T) a b) :
    ∀ j : Int, 0<j → ∃ n, ∀ w, Late (ordinary G a b) n w → ¬Sep j (atom 0) w := by
  intro j hj
  have j2 := mulPos (show (0:Int)<2 from positive 1) hj
  obtain ⟨P,hP,bnd⟩ := CubicTiltFTC.major a b
  let h := (2*j)*(P+P)+1
  have hh : 0<h := tri (mulPos j2 (tri hP (FiniteModulusSum.int_sum P P hP hP).1))
    (weak (show 2*j*(P+P)<h from refl _))
  let T := unit hh
  obtain ⟨n,f⟩ := small T (positive 0) ((2*j)*M) (mulPos j2 hm)
  refine ⟨n,?_⟩
  rintro v ⟨i,ni,p⟩ e
  have ab := weak (OrdinaryTag.positive_span p)
  obtain ⟨w,r,g⟩ := budget upper T (weak (positive 0)) p (refl _) (refl _)
  have small₀ : ¬Sep (2*j) (atom 0) (area a b T) :=
    low_budget hh (PacketMeshExact.width_budget j2 (bnd a ⟨refl _,ab⟩) (bnd b ⟨ab,refl _⟩))
  have large₀ := high_budget (f i ni w r)
  have e' := CutMesh.right hj g e
  exact CircleCompletion.joinNear small₀ large₀ (GaugeReplay.carrySep
    (show Same (atom 0) (add (atom 0) (atom 0)) from rfl) rfl e')

def Nonnegative (G : Graph) (a b : Value) :=
  ∀ t v, le a t → le t b → G t v → le (atom 0) v

private theorem nonnegative_sum (h : Nonnegative G a b)
    {k : Int} {v : Value} (m : Sum G k x y v) (ax : le a x) (yb : le y b) :
    le (atom 0) v := by
  induction m with
  | @leaf x y t v xy fine xt ty g =>
    have q := h t v (trans ax xt) (trans ty yb) g
    dsimp only [le,atom] at q
    rw [zeroTimes,timesComm v.v 1,Int.one_mul] at q
    exact area_nonneg xy q
  | join p q l r =>
    exact addLe (l ax (trans (weak (OrdinaryTag.positive_span q)) yb))
      (r (trans ax (weak (OrdinaryTag.positive_span p))) yb)

theorem exact (ab : lt a b) (zero : ∀ x,G x (atom 0)) (nn : Nonnegative G a b)
    {M : Int} (hm : 0<M) (upper : UpperBound G M a b) :
    IsCut (ordinary G a b) ↔ ∀ T : Value, 0<T.v → Vanishes (high G T) a b := by
  constructor
  · intro h
    exact OrdinarySuperlevel.superlevel_vanishes ab zero (MixedCriterion.law h)
  intro h
  apply CleanCut.cut (OrdinaryTag.supply.mpr ⟨ab,fun t _ _ l r p q=>⟨t,atom 0,l,r,p,q,zero t⟩⟩)
  intro j hj
  obtain ⟨n,u⟩ := no_positive_mass upper hm h j hj
  refine ⟨n,?_⟩
  rintro v w hv hw e
  obtain ⟨i,ni,p⟩ := hw
  exact u v hv (CutMesh.left hj (nonnegative_sum nn p (refl _) (refl _)) e)

#print axioms budget
#print axioms no_positive_mass
#print axioms exact

theorem characterization (ab : lt a b) (zero : ∀ x,G x (atom 0)) (nn : Nonnegative G a b) :
    IsCut (ordinary G a b) ↔
    (∃ M : Int, 0<M ∧ UpperBound G M a b) ∧ (∀ T : Value, 0<T.v → Vanishes (high G T) a b) := by
  constructor
  · intro h
    have s := OrdinaryTag.supply.mpr ⟨ab,fun t _ _ l r p q=>⟨t,atom 0,l,r,p,q,zero t⟩⟩
    have c := MixedCriterion.law h
    obtain ⟨_,u,bnd⟩ := FixedBox.global ab (OrdinarySqueeze.promote s) (OrdinarySqueeze.near_cauchy s c)
    obtain ⟨M,hM,_,v⟩ := FiniteScalarModulus.bounded u
    exact ⟨⟨M,hM,fun t x at' tb e=>trans (bnd t x at' tb e).2 v⟩,OrdinarySuperlevel.superlevel_vanishes ab zero c⟩
  rintro ⟨⟨M,hM,p⟩,q⟩
  exact (exact ab zero nn hM p).mpr q

#print axioms characterization
end OrdinaryHeightCriterion
