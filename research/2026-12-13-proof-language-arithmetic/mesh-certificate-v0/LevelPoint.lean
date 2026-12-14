import LevelSteps
import PointCoherence
import BarTransfer
-- Adapted from CenteredGraph and WeakAnchored. Intersect neighborhoods
-- using supplied real ordinate names, not exact rational graph witnesses.
set_option autoImplicit false
namespace LevelPoint
open ModulusZone (Value)
open RelationalTail (Family Supply Below Sep Late Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open AnchoredMean (tilted tilt upper_iff slope_iff)
open WeakAnchored (mean Rise)
open CenteredGraph (Center)
open ReverseLocal (atPoint)
open ReadingLevels (Valid rows)
variable {a b x y z p q l u : Value} {P F : Value → Family}
variable {L U V W : Value → Prop}

def Band (F : Value → Family) (a b p q l u : Value) :=
  ∀ x, le a x → le x b → lt p x → lt x q →
      Lower (atPoint F x) l ∧ Upper (atPoint F x) u

def Trap (F : Value → Family) (a b : Value) (L U V W : Value → Prop) :=
  ∀ l u, V l → W u → ∃ p q, L p ∧ U q ∧ Band F a b p q l u

-- One derivative value cut per center, via proposition-valued existence.
-- No pair of moving secants and no tests quantified over subintervals.
def Pointwise (P : Value → Family) (F : Value → Family) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ V W, Core V W ∧ (∃ v, V v) ∧ (∃ w, W w) ∧ Trap F a b L U V W ∧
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


private theorem joint (ab : le a b) (c : Core L U)
    (lo : ∀ x, lt x a → L x) (hi : ∀ y, lt b y → U y)
    (lp : L p) (uq : U q) (lx : L x) (uy : U y) :
    ∃ t, le a t ∧ le t b ∧ lt p t ∧ lt t q ∧ lt x t ∧ lt t y := by
  obtain ⟨r,h,pr,xr⟩ : ∃ r, L r ∧ le p r ∧ le x r := by
    by_cases d : p.v*x.d<x.v*p.d
    · exact ⟨x,lx,weak d,refl _⟩
    exact ⟨p,lp,refl _,order d⟩
  obtain ⟨s,k,sq,sy⟩ : ∃ s, U s ∧ le s q ∧ le s y := by
    by_cases d : q.v*y.d<y.v*q.d
    · exact ⟨q,uq,refl _,weak d⟩
    exact ⟨y,uy,order d,refl _⟩
  obtain ⟨_,_,t,m,_,_,at',tb,_,small⟩ := CutMesh.shrink ab c lo hi h k 0
  have d : ¬Sep (Int.ofNat m+1) t t := fun e => noLt (refl _) (RelationalTail.pos (positive m) e)
  obtain ⟨rt,ts⟩ := small t d d
  exact ⟨t,at',tb,tl pr rt,tt ts sq,tl xr rt,tt ts sy⟩

theorem transfer (ab : le a b) (sup : Valid F a b) (c : Core L U)
    (lo : ∀ x, lt x a → L x) (hi : ∀ y, lt b y → U y)
    (d : Core V W) (v : ∃ x, V x) (w : ∃ y, W y) (h : Trap F a b L U V W)
    (bnd : Band F a b p q l u) (lp : L p) (uq : U q)
    (xl : lt x l) (uy : lt u y) : V x ∧ W y := by
  have meet (i j : Value) (r : V i) (s : W j) : le l j ∧ le i u := by
    obtain ⟨p',q',f,t,g⟩ := h i j r s
    obtain ⟨a',aa,bb,i',j',m,n⟩ := joint ab c lo hi lp uq f t
    obtain ⟨l',u'⟩ := bnd _ aa bb i' j'
    obtain ⟨z',w'⟩ := g _ aa bb m n
    have sa := (sup a' ⟨aa,bb⟩).1
    exact ⟨weak (CleanCut.separated sa l' w'),weak (CleanCut.separated sa z' u')⟩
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

def Anchored (P : Value → Family) (F : Value → Family) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ L U, Core L U →
    (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q l u, L p ∧ U q ∧ ¬Sep j l u ∧
      Band F a b p q l u ∧
      ∀ x y, le a x → le y b → lt x y → lt p x → lt y q →
        Rise (tilted P l) x y ∧ Rise (fun z => OrientedCut.reverse (tilted P u z)) x y


theorem anchored (ab : le a b) (sup : Valid F a b) (h : Pointwise P F a b) :
    Anchored P F a b := by
  intro j hj L U c lo hi
  obtain ⟨V,W,d,⟨v,i⟩,⟨w,o⟩,trap,_,_⟩ := h L U c lo hi
  have k := mulPos (positive 1) (mulPos (positive 1) hj)
  obtain ⟨l,u,vl,wu,narrow⟩ := CutMesh.narrow d i o k
  obtain ⟨l',u',ll,uu,small⟩ := WeakAnchored.relax hj narrow
  obtain ⟨p,q,lp,uq,band⟩ := trap _ _ vl wu
  refine ⟨p,q,l',u',lp,uq,small,?_,?_⟩
  · intro x ax xb px xq
    obtain ⟨ly,yu⟩ := band _ ax xb px xq
    exact ⟨CleanCut.lower_closed (weak ll) ly,CleanCut.upper_closed (weak uu) yu⟩
  intro x y ax yb _ px yq
  have atCenter (A B : Value → Prop) (g : Core A B)
      (f : ∀ z, lt z x → A z) (r : ∀ z, lt y z → B z) :
      Center (tilted P l') a b A B ∧
      Center (fun z => OrientedCut.reverse (tilted P u' z)) a b A B := by
    have low : ∀ z, lt z a → A z := fun z e => f _ (tt e ax)
    have high : ∀ z, lt b z → B z := fun z e => r _ (tl yb e)
    obtain ⟨I,J,t,m,n,b',s1,s2⟩ := h A B g low high
    obtain ⟨l1,u1⟩ := transfer ab sup g low high t m n b' band (f _ px) (r _ yq) ll uu
    exact ⟨s1 _ l1,s2 _ u1⟩
  have restrict (F : Value → Family) (A B : Value → Prop) (t : Center F a b A B) :
      Center F x y A B := by
    obtain ⟨p',q',M,k',v',s',g,f⟩ := t
    exact ⟨p',q',M,k',v',s',fun _ xz => g _ (tr ax xz),fun _ zy => f _ (tr zy yb)⟩
  exact ⟨fun A B g f r => restrict _ _ _ (atCenter A B g f r).1,
    fun A B g f r => restrict _ _ _ (atCenter A B g f r).2⟩

variable {k D w : Int}
private theorem gap_constant (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

private theorem mono (d : 0<D) (h : 0<w) (e : lt x y) :
    lt (SecantBand.scaled d w x) (SecantBand.scaled d w y) := by
  have g := ltScale d (ltScale h e)
  dsimp only [lt,SecantBand.scaled]
  simp only [slide,switch,timesComm] at g ⊢
  exact g

theorem common (h : Anchored P F a b) (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → GaugeBar.Bar x y) :
    LevelSteps.Common P F a b := by
  intro j hj L U core left right
  obtain ⟨p,q,l,u,lp,uq,narrow,g,test⟩ := h _ (mulPos (positive 1) (mulPos (positive 1) hj)) L U core left right
  obtain ⟨l',u',lo',hi',small⟩  := WeakAnchored.relax hj narrow
  refine ⟨p,q,l',u',lp,uq,small,?_,?_⟩
  · intro x ix px xq
    obtain ⟨m,n⟩ := g x ix.1 ix.2 px xq
    exact ⟨CleanCut.lower_closed (weak lo') m,CleanCut.upper_closed (weak hi') n⟩
  intro D d r t ar tb rt pr tq
  let x : Value := ⟨r,D,d⟩
  let y : Value := ⟨t,D,d⟩
  have xy : lt x y := by
    change r*D<t*D
    rw [timesComm r,timesComm t]
    exact ltScale d rt
  obtain ⟨lo,hi⟩ := test x y ar tb xy pr tq
  have bar := bars x y ar tb xy
  have read (z v w : Value) {i : Nat} (e : Late (ReverseLocal.atPoint P z) i w) :
      Late (tilted P v z) i (tilt z v w) := by
    obtain ⟨k,t',f⟩ := e
    exact ⟨k,t',w,f,rfl⟩
  have sp (v z : Value) (l : le x z) (r : le z y) : Supply (tilted P v z) := by
    intro i
    obtain ⟨w,e⟩ := s z (tr (show le a x from ar) l) (tr r (show le y b from tb)) i
    exact ⟨_,read z v w e⟩
  have fl := mean xy lo bar (sp l)
  have fu := mean xy hi bar (fun z l r => OrientedCut.supply (sp u z l r))
  have w := (gap _ _).mp rt
  have sm := mono d w lo'
  have bg := mono d w hi'
  have sepL := gap_constant sm
  have sepU := gap_constant bg
  have kl := mulPos (positive 1) (mulPos (SecantBand.scaled d (t-r) l').pos
    (SecantBand.scaled d (t-r) l).pos)
  have ku := mulPos (positive 1) (mulPos (SecantBand.scaled d (t-r) u).pos
    (SecantBand.scaled d (t-r) u').pos)
  obtain ⟨i,f⟩ := fl _ kl
  obtain ⟨o,e⟩ := fu _ ku
  constructor
  · refine ⟨_,kl,i,?_⟩
    intro z a'
    obtain ⟨b',a'',bv,av,rfl⟩ := PrimitiveIncrement.late.mp a'
    exact (RelationalTail.split sepL _).resolve_right (fun bad =>
      f _ _ (read x l _ av) (read y l _ bv) ((upper_iff d).mpr bad))
  · refine ⟨_,ku,o,?_⟩
    intro z a'
    obtain ⟨b',a'',bv,av,rfl⟩ := PrimitiveIncrement.late.mp a'
    exact (RelationalTail.split sepU _).resolve_left (fun bad =>
      e _ _ (OrientedCut.late.mpr ⟨_,read x u _ av,rfl⟩)
        (OrientedCut.late.mpr ⟨_,read y u _ bv,rfl⟩)
        (OrientedCut.reflected.mpr ((slope_iff d).mpr bad)))


theorem forget (h : Pointwise P F a b) :
    CenteredGraph.Pointwise P (fun _ _ => False) a b := by
  intro L U c lo hi
  obtain ⟨V,W,d,v,w,t,r,g⟩ := h L U c lo hi
  refine ⟨V,W,d,v,w,?_,r,g⟩
  intro l u vl wu
  obtain ⟨p,q,i,j,_⟩ := t l u vl wu
  refine ⟨p,q,i,j,?_⟩
  rintro _ _ _ _ _ _ ⟨_,_,bad,_⟩
  exact False.elim bad

theorem reverse (ab : lt a b) (bar : GaugeBar.Bar a b) (d : Valid F a b)
    (s : EndpointTest.Supplied P a b) (h : Pointwise P F a b) :
    Supply (rows F a b) ∧ RelationalTail.Cauchy (rows F a b) ∧ CutShape.IsCut (rows F a b) ∧
    ∀ p, (Lower (rows F a b) p ↔ Lower (GaugeWindow.increment P a b) p) ∧
      (Upper (rows F a b) p ↔ Upper (GaugeWindow.increment P a b) p) :=
  LevelSteps.reverse (weak ab) bar d s
    (common (anchored (weak ab) d h) s (fun x y _ _ _ => BarTransfer.transfer ab bar x y))
    (PrimitiveIncrement.below (PointCoherence.cauchy (forget h) (weak ab) (refl _))
      (PointCoherence.cauchy (forget h) (refl _) (weak ab)))

#print axioms transfer
#print axioms anchored
#print axioms common
#print axioms forget
#print axioms reverse
end LevelPoint
