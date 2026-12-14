import WeakAnchored
import DenseGauge
set_option autoImplicit false
namespace CenteredGraph
open ModulusZone (Value)
open RelationalTail (Family Supply Below Sep)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open AnchoredMean (tilted)
open AdjacentSplice (Sat)
variable {a b x y z p q l u : Value} {P : Value → Family} {G : Value → Value → Prop}
variable {L U V W : Value → Prop}

def Center (F : Value → Family) (a b : Value) (L U : Value → Prop) :=
  ∃ p q M, L p ∧ U q ∧ Supply M ∧
    (∀ x, le a x → lt p x → ¬U x → Below (F x) M) ∧
    (∀ y, le y b → lt y q → ¬L y → Below M (F y))

def Band (G : Value → Value → Prop) (a b p q l u : Value) :=
  ∀ x y, le a x → le x b → lt p x → lt x q → Sat G x y → le l y ∧ le y u

def Trap (G : Value → Value → Prop) (a b : Value) (L U V W : Value → Prop) :=
  ∀ l u, V l → W u → ∃ p q, L p ∧ U q ∧ Band G a b p q l u

-- One derivative value cut per center, via proposition-valued existence.
-- No pair of moving secants and no tests quantified over subintervals.
def Pointwise (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ V W, Core V W ∧ (∃ v, V v) ∧ (∃ w, W w) ∧ Trap G a b L U V W ∧
      (∀ l, V l → Center (tilted P l) a b L U) ∧
      (∀ u, W u → Center (fun z => OrientedCut.reverse (tilted P u z)) a b L U)

private theorem tr (p : le x y) (q : le y z) : le x z := by
  have f := scale z.pos p
  have g := scale x.pos q
  apply unscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem tl (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g


private theorem joint (ab : lt a b) (dense : DenseGauge.Dense G a b) (c : Core L U)
    (lo : ∀ x, lt x a → L x) (hi : ∀ y, lt b y → U y)
    (lp : L p) (uq : U q) (lx : L x) (uy : U y) :
    ∃ t z, le a t ∧ le t b ∧ lt p t ∧ lt t q ∧ lt x t ∧ lt t y ∧ Sat G t z := by
  obtain ⟨r,h,pr,xr⟩ : ∃ r, L r ∧ le p r ∧ le x r := by
    by_cases d : p.v*x.d<x.v*p.d
    · exact ⟨x,lx,weak d,refl _⟩
    exact ⟨p,lp,refl _,order d⟩
  obtain ⟨s,k,sq,sy⟩ : ∃ s, U s ∧ le s q ∧ le s y := by
    by_cases d : q.v*y.d<y.v*q.d
    · exact ⟨q,uq,refl _,weak d⟩
    exact ⟨y,uy,order d,refl _⟩
  obtain ⟨_,_,t,m,_,_,at',tb,⟨z,g⟩,_,small⟩ := DenseGauge.shrink ab dense c lo hi h k 0
  have d : ¬Sep (Int.ofNat m+1) t t := fun e => noLt (refl _) (RelationalTail.pos (positive m) e)
  obtain ⟨rt,ts⟩ := small t d d
  exact ⟨t,z,at',tb,tl pr rt,tt ts sq,tl xr rt,tt ts sy,g⟩

theorem transfer (ab : lt a b) (dense : DenseGauge.Dense G a b) (c : Core L U)
    (lo : ∀ x, lt x a → L x) (hi : ∀ y, lt b y → U y)
    (d : Core V W) (v : ∃ x, V x) (w : ∃ y, W y) (h : Trap G a b L U V W)
    (bnd : Band G a b p q l u) (lp : L p) (uq : U q)
    (xl : lt x l) (uy : lt u y) : V x ∧ W y := by
  have meet (i j : Value) (r : V i) (s : W j) : le l j ∧ le i u := by
    obtain ⟨p',q',f,t,g⟩ := h i j r s
    obtain ⟨a',z,aa,bb,i',j',m,n,e⟩ := joint ab dense c lo hi lp uq f t
    obtain ⟨l',u'⟩ := bnd _ _ aa bb i' j' e
    obtain ⟨z',w'⟩ := g _ _ aa bb m n e
    exact ⟨tr l' w',tr z' u'⟩
  obtain ⟨i,r⟩ := v
  obtain ⟨j,s⟩ := w
  constructor
  · apply (d.locate x l xl).resolve_right
    intro bad
    obtain ⟨z,t,k⟩ := d.right l bad
    exact noLt (meet i z r k).1 t
  apply (d.locate u y uy).resolve_left
  intro bad
  obtain ⟨z,t,k⟩ := d.left u bad
  exact noLt (meet z j k s).2 t

theorem anchored (ab : lt a b) (dense : DenseGauge.Dense G a b) (h : Pointwise P G a b) :
    WeakAnchored.Anchored P G a b := by
  intro j hj L U c lo hi
  obtain ⟨V,W,d,⟨v,i⟩,⟨w,o⟩,trap,_,_⟩ := h L U c lo hi
  have k := mulPos (positive 1) (mulPos (positive 1) hj)
  obtain ⟨l,u,vl,wu,narrow⟩ := CutMesh.narrow d i o k
  obtain ⟨l',u',ll,uu,small⟩ := WeakAnchored.relax hj narrow
  obtain ⟨p,q,lp,uq,band⟩ := trap _ _ vl wu
  refine ⟨p,q,l',u',lp,uq,small,?_,?_⟩
  · intro x y ax xb px xq e
    obtain ⟨ly,yu⟩ := band _ _ ax xb px xq e
    exact ⟨tr (weak ll) ly,tr yu (weak uu)⟩
  intro x y ax yb _ px yq
  have atCenter (A B : Value → Prop) (g : Core A B)
      (f : ∀ z, lt z x → A z) (r : ∀ z, lt y z → B z) :
      Center (tilted P l') a b A B ∧
      Center (fun z => OrientedCut.reverse (tilted P u' z)) a b A B := by
    have low : ∀ z, lt z a → A z := fun z e => f _ (tt e ax)
    have high : ∀ z, lt b z → B z := fun z e => r _ (tl yb e)
    obtain ⟨I,J,t,m,n,b',s1,s2⟩ := h A B g low high
    obtain ⟨l1,u1⟩ := transfer ab dense g low high t m n b' band (f _ px) (r _ yq) ll uu
    exact ⟨s1 _ l1,s2 _ u1⟩
  have restrict (F : Value → Family) (A B : Value → Prop) (t : Center F a b A B) :
      Center F x y A B := by
    obtain ⟨p',q',M,k',v',s',g,f⟩ := t
    exact ⟨p',q',M,k',v',s',fun _ xz => g _ (tr ax xz),fun _ zy => f _ (tr zy yb)⟩
  exact ⟨fun A B g f r => restrict _ _ _ (atCenter A B g f r).1,
    fun A B g f r => restrict _ _ _ (atCenter A B g f r).2⟩

theorem common (ab : lt a b) (dense : DenseGauge.Dense G a b) (h : Pointwise P G a b)
    (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → GaugeBar.Bar x y) :
    SecantBand.Common P G a b :=
  WeakAnchored.common (anchored ab dense h) s bars

#print axioms joint
#print axioms transfer
#print axioms anchored
#print axioms common
end CenteredGraph
