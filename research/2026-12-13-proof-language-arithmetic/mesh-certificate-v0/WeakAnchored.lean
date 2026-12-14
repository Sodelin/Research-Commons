import AnchoredMean
set_option autoImplicit false
namespace WeakAnchored
open AnchoredMean (tilt tilted slope_iff upper_iff)
open ModulusZone (Value)
open RelationalTail (Family Late Supply Below Sep Lower Upper mid)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open GaugeBar (Branch Left Right Bar)
variable {a b x y z p q : Value} {A B C : Family}

theorem through (s : Supply B) (l : Below A B) (r : Below B C) : Below A C := by
  intro k hk
  have hp := mulPos (positive 1) hk
  obtain ⟨i,u⟩ := l _ hp
  obtain ⟨j,v⟩ := r _ hp
  obtain ⟨y,g⟩ := s (i+j)
  refine ⟨i+j,fun x z f w e => ?_⟩
  exact u x y (RelationalTail.lower_cutoff (Nat.le_add_right _ _) f)
    (RelationalTail.lower_cutoff (Nat.le_add_right _ _) g)
    ((RelationalTail.split e y).resolve_left (v y z
      (RelationalTail.lower_cutoff (Nat.le_add_left _ _) g)
      (RelationalTail.lower_cutoff (Nat.le_add_left _ _) w)))

-- Only non-strict bounds, including for separated endpoints.
def Rise (F : Value → Family) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q M, L p ∧ U q ∧ Supply M ∧
      (∀ x, le a x → lt p x → ¬U x → Below (F x) M) ∧
      (∀ y, le y b → lt y q → ¬L y → Below M (F y))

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
    (s : ∀ x, le a x → le x b → Supply (F x)) : Below (F a) (F b) := by
  let Q (x y : Value) := le a x → le y b → lt x y → Below (F x) (F y)
  apply bar Q _ _ (refl _) (refl _) ab
  · intro x y left right ax yb xy
    obtain ⟨l,r⟩ := middle xy
    have am := tr ax (weak l)
    have mb := tr (weak r) yb
    have u := left ax mb l
    have v := right am yb r
    exact through (s _ am mb) u v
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
  exact ⟨N,fun _ _ _ => through m (f _ ax u notR) (d _ yb v notL)⟩

#print axioms through
#print axioms mean

variable {P : Value → Family} {G : Value → Value → Prop}

def Anchored (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ L U, Core L U →
    (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q l u, L p ∧ U q ∧ ¬Sep j l u ∧
      (∀ x y, le a x → le x b → lt p x → lt x q →
        AdjacentSplice.Sat G x y → le l y ∧ le y u) ∧
      ∀ x y, le a x → le y b → lt x y → lt p x → lt y q →
        Rise (tilted P l) x y ∧ Rise (fun z => OrientedCut.reverse (tilted P u z)) x y


variable {k D w : Int}

theorem relax (hk : 0<k) {l u : Value} (h : ¬Sep (2*(2*k)) l u) :
    ∃ l' u', lt l' l ∧ lt u u' ∧ ¬Sep k l' u' := by
  have h1 := mulPos (positive 1) hk
  have h2 := mulPos (positive 1) h1
  have small (x : Value) {j : Int} (p : 0<j) :
      ∃ y z, lt y x ∧ lt x z ∧ ¬Sep j y x ∧ ¬Sep j x z := by
    have d : ¬Sep j x x := fun e => noLt (refl _) (RelationalTail.pos p e)
    obtain ⟨i,o⟩ := (GaugeBalls.interval p).mpr (And.intro d d)
    obtain ⟨l,m⟩ := middle (show lt _ _ from i)
    obtain ⟨r,t⟩ := middle (show lt _ _ from o)
    exact ⟨_,_,m,r,((GaugeBalls.interval p).mp ⟨l,tl (weak m) o⟩).1,
      ((GaugeBalls.interval p).mp ⟨tt i (weak r),t⟩).2⟩
  obtain ⟨x,_,a',_,p,_⟩ := small l h1
  obtain ⟨_,y,_,b',_,q⟩ := small u h2
  exact ⟨x,y,a',b',fun e =>
    h ((RelationalTail.split ((RelationalTail.split e l).resolve_left p) u).resolve_right q)⟩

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

theorem common (h : Anchored P G a b) (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → Bar x y) :
    SecantBand.Common P G a b := by
  intro j hj L U core left right
  obtain ⟨p,q,l,u,lp,uq,narrow,g,test⟩ := h _ (mulPos (positive 1) (mulPos (positive 1) hj)) L U core left right
  obtain ⟨l',u',lo',hi',small⟩ := relax hj narrow
  refine ⟨p,q,l',u',lp,uq,small,?_,?_⟩
  · intro x y ax xb px xq graph
    obtain ⟨m,n⟩ := g x y ax xb px xq graph
    exact ⟨tr (weak lo') m,tr n (weak hi')⟩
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

#print axioms relax
#print axioms common
end WeakAnchored
