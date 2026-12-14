import GaugeBar
import SecantBand
set_option autoImplicit false
namespace AnchoredMean
open ModulusZone (Value)
open RelationalTail (Family Late Supply Below Sep Lower Upper mid)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open GaugeBar (Branch Left Right Bar)
variable {a b x y z p q : Value} {A B C : Family}

def Up (A B : Family) :=
  ∃ k : Int, 0<k ∧ ∃ i, ∀ x y, Late A i x → Late B i y → Sep k x y

theorem through (s : Supply B) (l : Below A B) (r : Below B C)
    (e : Up A B ∨ Up B C) : Up A C := by
  rcases e with ⟨k,h,i,u⟩|⟨k,h,i,u⟩
  · have hp := mulPos (positive 1) h
    obtain ⟨j,t⟩ := r _ hp
    obtain ⟨y,g⟩ := s (i+j)
    refine ⟨_,hp,i+j,fun x z f w => ?_⟩
    exact (RelationalTail.split (u x y (RelationalTail.lower_cutoff (Nat.le_add_right _ _) f)
      (RelationalTail.lower_cutoff (Nat.le_add_right _ _) g)) z).resolve_right
      (t y z (RelationalTail.lower_cutoff (Nat.le_add_left _ _) g)
        (RelationalTail.lower_cutoff (Nat.le_add_left _ _) w))
  · have hp := mulPos (positive 1) h
    obtain ⟨j,t⟩ := l _ hp
    obtain ⟨y,g⟩ := s (i+j)
    refine ⟨_,hp,i+j,fun x z f w => ?_⟩
    exact (RelationalTail.split (u y z (RelationalTail.lower_cutoff (Nat.le_add_right _ _) g)
      (RelationalTail.lower_cutoff (Nat.le_add_right _ _) w)) x).resolve_left
      (t x y (RelationalTail.lower_cutoff (Nat.le_add_left _ _) f)
        (RelationalTail.lower_cutoff (Nat.le_add_left _ _) g))

private theorem strictWeak (h : Up A B) : Below A B := by
  obtain ⟨k,p,i,w⟩ := h
  intro j q
  exact ⟨i,fun x y l r e => noLt (weak (RelationalTail.pos p (w x y l r)))
    (RelationalTail.pos q e)⟩

-- Local one-anchor test for a tilted primitive. No pair of moving
-- secants is tested. The central family need not have a chosen limit.
def Rise (F : Value → Family) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q M, L p ∧ U q ∧ Supply M ∧
      (∀ x, le a x → lt p x → ¬U x → Below (F x) M ∧ (L x → Up (F x) M)) ∧
      (∀ y, le y b → lt y q → ¬L y → Below M (F y) ∧ (U y → Up M (F y)))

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

private theorem halves (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

private theorem middle (h : lt x y) : lt x (mid x y) ∧ lt (mid x y) y := by
  have d : 1≤y.v*x.d-x.v*y.d := (gap _ _).mp h
  have c : Sep (x.d*y.d) x y := by
    have j := scale (mulPos x.pos y.pos) d
    rw [timesComm _ 1,Int.one_mul] at j
    exact j
  have s := RelationalTail.halve c
  have k := mulPos (positive 1) (mulPos x.pos y.pos)
  exact ⟨RelationalTail.pos k s.1,RelationalTail.pos k s.2⟩

variable {l r : Nat → Value}

private theorem bounds (h : Branch a b l r) (ab : le a b) (i : Nat) :
    le (l i) (r i) := by
  induction i with
  | zero => rw [h.1,h.2.1];exact ab
  | succ i ih =>
    rcases h.2.2 i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
    · exact (halves ih).1
    exact (halves ih).2

private theorem nested (h : Branch a b l r) (ab : le a b) {i j : Nat} (ij : i≤j) :
    le (l i) (l j) ∧ le (r j) (r i) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero ij];exact ⟨refl _,refl _⟩
  | succ j ih =>
    cases Nat.eq_or_lt_of_le ij with
    | inl e => rw [e];exact ⟨refl _,refl _⟩
    | inr t =>
      obtain ⟨u,v⟩ := ih (Nat.le_of_lt_succ t)
      obtain ⟨g,f⟩ := halves (bounds h ab j)
      rcases h.2.2 j with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
      · exact ⟨u,tr f v⟩
      exact ⟨tr u g,v⟩


theorem mean {F : Value → Family} (ab : lt a b) (h : Rise F a b) (bar : Bar a b)
    (s : ∀ x, le a x → le x b → Supply (F x)) : Up (F a) (F b) := by
  let Q (x y : Value) := le a x → le y b → lt x y → Up (F x) (F y)
  apply bar Q _ _ (refl _) (refl _) ab
  · intro x y left right ax yb xy
    obtain ⟨l,r⟩ := middle xy
    have am := tr ax (weak l)
    have mb := tr (weak r) yb
    have u := left ax mb l
    have v := right am yb r
    exact through (s _ am mb) (strictWeak u) (strictWeak v) (.inl u)
  intro l r g
  have w : le a b := weak ab
  have core := GaugeBar.cut g w
  obtain ⟨p,q,M,⟨i,t⟩,⟨j,e⟩,m,f,d⟩ := h _ _ core
    (fun x z => ⟨0,by rw [g.1];exact z⟩) (fun x z => ⟨0,by rw [g.2.1];exact z⟩)
  let N := i+j
  have u := tt t (nested g w (Nat.le_add_right i j)).1
  have v := tl (nested g w (Nat.le_add_left j i)).2 e
  obtain ⟨ax,yb⟩ := nested g w (Nat.zero_le N)
  rw [g.1] at ax
  rw [g.2.1] at yb
  have notR : ¬Right r (l N) := by
    rintro ⟨k,bad⟩
    have z := nested g w (Nat.le_add_right N k)
    have o := nested g w (Nat.le_add_left k N)
    exact noLt (tr z.1 (tr (bounds g w _) o.2)) bad
  have notL : ¬Left l (r N) := by
    rintro ⟨k,bad⟩
    have z := nested g w (Nat.le_add_right N k)
    have o := nested g w (Nat.le_add_left k N)
    exact noLt (tr o.1 (tr (bounds g w _) z.2)) bad
  obtain ⟨a',a''⟩ := f _ ax u notR
  obtain ⟨b',b''⟩ := d _ yb v notL
  exact ⟨N,fun _ _ xy => through m a' b' ((core.locate _ _ xy).imp a'' b'')⟩

#print axioms through
#print axioms mean

def tilt (x l f : Value) : Value :=
  ⟨f.v*(x.d*l.d) - x.v*l.v*f.d, f.d*(x.d*l.d),mulPos f.pos (mulPos x.pos l.pos)⟩

def tilted (P : Value → Family) (l x : Value) : Family :=
  fun i z => ∃ f, ReverseLocal.atPoint P x i f ∧ z=tilt x l f

private theorem exchange (a b c d : Int) :
    (a-b)-(c-d)=(a-c)-(b-d) := by
  rw [Int.sub_eq_add_neg (a:=a-b),Int.sub_eq_add_neg (a:=a-c),diff,diff,
    Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,
    shuffle,shuffle a (-c),comm (-b) (-c)]

variable {D u v k : Int} {l' f g : Value}

private theorem calc_diff (a b c d U V W : Int) :
    (b*W-V*d)*(c*W)-(a*W-U*c)*(d*W) =
      W*((b*c-a*d)*W-(V-U)*(d*c)) := by
  rw [subTimes,subTimes,exchange]
  apply anti <;> simp only [timesSub,subTimes,slide,timesComm,switch] <;> exact refl _

theorem slope_iff (d : 0<D) :
    Sep k (tilt ⟨u,D,d⟩ l' f) (tilt ⟨v,D,d⟩ l' g) ↔
      Sep k (SecantBand.scaled d (v-u) l') (EndpointMotion.add g (OrientedCut.neg f)) := by
  dsimp only [RelationalTail.Sep,tilt,SecantBand.scaled,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg]
  rw [calc_diff,switch k (D*l'.d),←subTimes v u,timesComm (-f.v),timesNeg,timesComm g.d f.v,
    ←Int.sub_eq_add_neg]
  have eq : f.d*(D*l'.d)*(g.d*(D*l'.d))=(D*l'.d)*(D*l'.d*(g.d*f.d)) := by
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [eq]
  exact ⟨unscale (mulPos d l'.pos),scale (mulPos d l'.pos)⟩

theorem upper_iff (d : 0<D) :
    Sep k (tilt ⟨v,D,d⟩ l' g) (tilt ⟨u,D,d⟩ l' f) ↔
      Sep k (EndpointMotion.add g (OrientedCut.neg f)) (SecantBand.scaled d (v-u) l') := by
  dsimp only [RelationalTail.Sep,tilt,SecantBand.scaled,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg]
  rw [calc_diff,switch k (D*l'.d),←subTimes u v,timesComm (-f.v),timesNeg,timesComm g.d f.v,
    ←Int.sub_eq_add_neg]
  have eq : g.d*(D*l'.d)*(f.d*(D*l'.d))=(D*l'.d)*(g.d*f.d*(D*l'.d)) := by
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [eq,timesComm f.d g.d,←diff (g.v*f.d) (f.v*g.d),←diff v u]
  have neg (i j : Int) : (-i)*j = -(i*j) := by rw [timesComm,timesNeg,timesComm]
  have negSub (a b : Int) : (-a)-(-b)=b-a := by
    rw [←diff b a,Int.sub_eq_add_neg (a:=a),flipSum];rfl
  rw [neg,neg,neg,negSub]
  exact ⟨unscale (mulPos d l'.pos),scale (mulPos d l'.pos)⟩

#print axioms exchange
#print axioms calc_diff
#print axioms slope_iff
#print axioms upper_iff

variable {P : Value → Family} {G : Value → Value → Prop}

def Anchored (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ L U, Core L U →
    (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q l u, L p ∧ U q ∧ ¬Sep j l u ∧
      (∀ x y, le a x → le x b → lt p x → lt x q →
        AdjacentSplice.Sat G x y → le l y ∧ le y u) ∧
      ∀ x y, le a x → le y b → lt x y → lt p x → lt y q →
        Rise (tilted P l) x y ∧ Rise (fun z => OrientedCut.reverse (tilted P u z)) x y

theorem common (h : Anchored P G a b) (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → Bar x y) :
    SecantBand.Common P G a b := by
  intro j hj L U core left right
  obtain ⟨p,q,l,u,lp,uq,narrow,g,test⟩ := h j hj L U core left right
  refine ⟨p,q,l,u,lp,uq,narrow,g,?_⟩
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
  obtain ⟨k,hk,i,f⟩ := mean xy lo bar (sp l)
  obtain ⟨m,hm,o,e⟩ := mean xy hi bar (fun z l r => OrientedCut.supply (sp u z l r))
  constructor
  · refine ⟨k,hk,i,?_⟩
    intro w a'
    obtain ⟨b',a'',bv,av,rfl⟩ := PrimitiveIncrement.late.mp a'
    exact (slope_iff d).mp (f _ _ (read x l _ av) (read y l _ bv))
  · refine ⟨m,hm,o,?_⟩
    intro w a'
    obtain ⟨b',a'',bv,av,rfl⟩ := PrimitiveIncrement.late.mp a'
    exact (upper_iff d).mp (OrientedCut.reflected.mp (e _ _
      (OrientedCut.late.mpr ⟨_,read x u _ av,rfl⟩)
      (OrientedCut.late.mpr ⟨_,read y u _ bv,rfl⟩)))

#print axioms common
end AnchoredMean
