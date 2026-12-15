import ConservativeTags
import OrdinaryPointEdit
import SignedHeightCriterion
set_option autoImplicit false
namespace VisibleConservative
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RelationalTail (Supply Cauchy Late Sep)
open OrdinaryTag (Sum ordinary)
open MovingWindow (atom Near)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open ConservativeTags (translate)
open Spike.Stack (exchange symV)
variable {G D : Graph} {a b x y z : Value}

def support (G : Graph) (t : Value) := ∃ v, G t v
def visible (G D : Graph) : Graph := fun t v => Same v (atom 0) ∨ (D t v ∧ support G t)

theorem retains (zero : ∀ x,D x (atom 0)) (x v : Value) :
    translate G D x v ↔ translate G (visible G D) x v := by
  constructor
  · rintro ⟨g,d,h,w,e⟩
    exact ⟨g,d,h,.inr ⟨w,g,h⟩,e⟩
  rintro ⟨g,d,h,w,e⟩
  cases w with
  | inl r => exact ⟨g,atom 0,h,zero _,same_trans e (GaugeReplay.carryAdd rfl r)⟩
  | inr r => exact ⟨g,d,h,r.1,e⟩

private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  have one (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [zeroTimes,Int.add_zero,one,one]

private theorem zero_area (x y : Value) : Same (area x y (atom 0)) (atom 0) := by
  dsimp only [Same,area,atom]
  rw [timesComm _ 0,zeroTimes,zeroTimes,zeroTimes]

private theorem choose_cell (d : Dense G a b) (ax : le a x) (xy : lt x y) (yb : le y b) :
    ∃ t v, le x t ∧ le t y ∧ G t v := by
  obtain ⟨c,p,q⟩ := CutHost.dense (CutHost.embed.mpr xy)
  have xy' := FreeReflection.interior d ax xy yb (fun _ _ _ _ e=>e)
  obtain ⟨t,v,l,r,_,_,g⟩ := xy' c x y (weak (CutHost.embed.mp p)) (weak (CutHost.embed.mp q))
    (CutHost.embed.mp p) (CutHost.embed.mp q)
  exact ⟨t,v,l,r,g⟩

private theorem le_trans {x y z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

/-- At a zero-only leaf the tag may be moved inside its original cell to
    find a baseline reading. No nonzero tag is moved, and widths are fixed. -/
theorem fuse (zero : ∀ t,D t (atom 0)) (d : Dense G a b) {k : Int}
    (s : Sum (visible G D) k x y z) (ax : le a x) (yb : le y b) :
    ∃ u v, Sum G k x y u ∧ Sum (translate G D) k x y v ∧ Same v (add u z) := by
  induction s with
  | @leaf x y t w xy f l r g =>
    cases g with
    | inl e =>
      obtain ⟨q,u,l',r',p⟩ := choose_cell d ax xy yb
      have h : translate G D q u := ⟨u,atom 0,p,zero q,(neutral u).symm⟩
      have ez := same_trans (GaugeReplay.carryArea rfl rfl e) (zero_area x y)
      exact ⟨_,_,.leaf xy f l' r' p,.leaf xy f l' r' h,
        (same_trans (GaugeReplay.carryAdd rfl ez) (neutral _)).symm⟩
    | inr h =>
      obtain ⟨r',u,p⟩ := h
      exact ⟨_,_,.leaf xy f l r p,.leaf xy f l r ⟨u,w,p,r',rfl⟩,GaugeLedger.linear _ _ _ _⟩
  | join u v l r =>
    obtain ⟨g,h,p,q,e⟩ := l ax (le_trans (weak (OrdinaryTag.positive_span v)) yb)
    obtain ⟨i,j,s,t,f⟩ := r (le_trans ax (weak (OrdinaryTag.positive_span u))) yb
    refine ⟨_,_,.join p s,.join q t,?_⟩
    rw [exchange]
    exact GaugeReplay.carryAdd e f

theorem necessary (zero : ∀ t,D t (atom 0)) (d : Dense G a b)
    (h : Cauchy (ordinary (translate G D) a b)) :
    ∀ j : Int, 0<j → ∃ n, ∀ w, Late (ordinary (visible G D) a b) n w → Near j w (atom 0) := by
  intro j hj
  obtain ⟨i,p⟩ := h j hj
  refine ⟨i,?_⟩
  rintro w ⟨k,ik,r⟩
  obtain ⟨u,v,x,y,e⟩ := fuse zero d r (refl _) (refl _)
  have u' : Late (ordinary (translate G D) a b) i u := ⟨k,ik,ConservativeTags.includes zero x⟩
  have v' : Late (ordinary (translate G D) a b) i v := ⟨k,ik,y⟩
  constructor
  · intro bad
    have t := (FamilyFTC.shiftSep w (atom 0) u j).mpr bad
    rw [symV w u,symV (atom 0) u] at t
    exact p u v u' v' (GaugeReplay.carrySep e.symm (neutral _ ) t)
  intro bad
  have t := (FamilyFTC.shiftSep (atom 0) w u j).mpr bad
  rw [symV (atom 0) u,symV w u] at t
  exact p v u v' u' (GaugeReplay.carrySep (neutral _) e.symm t)

theorem exact (zero : ∀ t,D t (atom 0)) (g : Integrates G a b) :
    Integrates (translate G D) a b ↔ Cauchy (ordinary (visible G D) a b) := by
  constructor
  · intro h j hj
    have j2 := mulPos (show (0:Int)<2 from positive 1) hj
    obtain ⟨i,f⟩ := necessary zero (OrdinaryTag.supply.mp g.1).2 (MixedCriterion.law h.2) (2*j) j2
    refine ⟨i,fun v w hv hw=>?_⟩
    have p := f _ hv
    have q := f _ hw
    exact (TubeAtlas.near_join q ⟨p.2,p.1⟩).1
  intro h
  exact (OrdinaryPointEdit.congr (retains zero)).mpr
    (ConservativeTags.sufficient (fun _=>.inl rfl) g h).1

theorem conservation (zero : ∀ t,D t (atom 0)) (g : Integrates G a b)
    (h : Integrates (translate G D) a b) : SameTests G (translate G D) a b := by
  have v := ConservativeTags.sufficient (fun _=>.inl rfl) g ((exact zero g).mp h)
  intro w
  have t := OrdinaryPointEdit.pointwise (a:=a) (b:=b) (retains (G:=G) zero) w
  exact ⟨(v.2 w).1.trans t.1.symm,(v.2 w).2.trans t.2.symm⟩

#print axioms retains
#print axioms fuse
#print axioms necessary
#print axioms exact
#print axioms conservation

open OrientedCut (neg)
open OrdinaryFootprint (Vanishes)
open OrdinarySuperlevel (high)
open OrdinarySignedFootprint (low reflected)
open OrdinaryHeightCriterion (UpperBound)

private theorem nonpositive_zero {v T : Value} (h : Same v (atom 0)) (p : 0<T.v) :
    ¬le T v := by
  intro e
  have j := GaugeReplay.carryLe rfl h e
  change T.v*1≤0*T.d at j
  rw [timesComm T.v,Int.one_mul,zeroTimes] at j
  exact noLt j p

private theorem nonnegative_zero {v T : Value} (h : Same v (atom 0)) (p : 0<T.v) :
    ¬le v (neg T) := by
  intro e
  have j := GaugeReplay.carryLe h rfl e
  change 0*T.d≤(-T.v)*1 at j
  rw [zeroTimes,timesComm (-T.v),Int.one_mul] at j
  have z := negOrder j
  rw [Int.neg_neg,Int.neg_zero] at z
  exact noLt z p

theorem high_mask (T : Value) (p : 0<T.v) (t : Value) :
    high (visible G D) T t ↔ support G t ∧ high D T t := by
  constructor
  · rintro ⟨v,e,h⟩
    cases e with
    | inl q => exact False.elim (nonpositive_zero q p h)
    | inr q => exact ⟨q.2,v,q.1,h⟩
  rintro ⟨s,v,d,h⟩
  exact ⟨v,.inr ⟨d,s⟩,h⟩

theorem low_mask (T : Value) (p : 0<T.v) (t : Value) :
    low (visible G D) T t ↔ support G t ∧ low D T t := by
  constructor
  · rintro ⟨v,e,h⟩
    cases e with
    | inl q => exact False.elim (nonnegative_zero q p h)
    | inr q => exact ⟨q.2,v,q.1,h⟩
  rintro ⟨s,v,d,h⟩
  exact ⟨v,.inr ⟨d,s⟩,h⟩

theorem signed_criterion (zero : ∀ t,D t (atom 0)) (g : Integrates G a b) :
    Integrates (translate G D) a b ↔
    (∃ M : Int,0<M ∧ UpperBound (visible G D) M a b) ∧
    (∃ M : Int,0<M ∧ UpperBound (reflected (visible G D)) M a b) ∧
    ∀ T : Value,0<T.v →
      Vanishes (fun t=>support G t ∧ high D T t) a b ∧
      Vanishes (fun t=>support G t ∧ low D T t) a b := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  have z : ∀ t,visible G D t (atom 0) := fun _=>.inl rfl
  have s : Supply (ordinary (visible G D) a b) :=
    OrdinaryTag.supply.mpr ⟨ab,fun t _ _ a b l r=>⟨t,atom 0,a,b,l,r,z t⟩⟩
  have c : Cauchy (ordinary (visible G D) a b) ↔ Integrates (visible G D) a b :=
    ⟨fun h=>⟨s,CleanCut.cut s h⟩,fun h=>MixedCriterion.law h.2⟩
  refine (exact zero g).trans (c.trans ((SignedHeightCriterion.iff_tails ab z).trans ?_))
  constructor
  · rintro ⟨b,c,h⟩
    exact ⟨b,c,fun T p=> ⟨FootprintIdeal.subset (fun t=> (high_mask T p t).mpr) (h T p).1,
      FootprintIdeal.subset (fun t=> (low_mask T p t).mpr) (h T p).2⟩⟩
  rintro ⟨b,c,h⟩
  exact ⟨b,c,fun T p=> ⟨FootprintIdeal.subset (fun t=> (high_mask T p t).mp) (h T p).1,
    FootprintIdeal.subset (fun t=> (low_mask T p t).mp) (h T p).2⟩⟩

#print axioms high_mask
#print axioms low_mask
#print axioms signed_criterion
end VisibleConservative
