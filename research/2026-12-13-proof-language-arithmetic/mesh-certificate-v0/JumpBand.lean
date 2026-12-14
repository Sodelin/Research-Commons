import IntrinsicCharts
import BoundedSeam
set_option autoImplicit false
namespace JumpBand
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open IntrinsicGauge (Assignment Gauge Cover Sum Low High cross)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open CutHost (Point name name_exact total)
open RelationalTail (Supply Cauchy Lower Upper)
variable {a b c d x y z p q r l u : Value} {i j k : Int} {D E F : Assignment} {A B : Gauge}

-- Rational order arithmetic from IntrinsicGauge.
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]


private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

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




open AdjacentSplice (delta Same)
open RelationalTail (Sep)

variable {L U : Value → Prop}

open IntrinsicCharts (Trace compare)
open MovingWindow (atom)
open CutHost (rat)
variable {s v w m n f g h t : Value}
private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h];exact refl _

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩


def zero := atom 0
def one := atom 1

-- Closed ordinate boxes instead of a selected Cauchy ordinate.
-- The middle chart may straddle b. No single tag need decide its side.
def patch (b r s : Value) : Gauge := fun L U p q l u =>
  L p ∧ U q ∧ ((q=b ∧ l=zero ∧ u=zero) ∨ (p=b ∧ l=one ∧ u=one) ∨
    (p=r ∧ q=s ∧ l=zero ∧ u=one))

theorem covers (rb : lt r b) (bs : lt b s)
    (d : Core L U) (lo : ∀ t, lt t a → L t) (hi : ∀ t, lt c t → U t) :
    ∃ p q l u, patch b r s L U p q l u := by
  rcases d.locate r b rb with lr|ub
  · rcases d.locate b s bs with lb|us
    · obtain ⟨q,cq⟩ := (rat c).right
      exact ⟨b,q,one,one,lb,hi _ cq,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    exact ⟨r,s,zero,one,lr,us,.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩
  obtain ⟨p,pa⟩ := (rat a).left
  exact ⟨p,b,zero,zero,lo _ pa,ub,.inl ⟨rfl,rfl,rfl⟩⟩

def Choices (b : Value) (L U : Value → Prop) (y : Value) :=
  (¬L b ∧ y=zero) ∨ (¬U b ∧ y=one)

theorem left_of (h : lt x b) : Choices b (rat x).L (rat x).U y ↔ y=zero := by
  constructor
  · rintro (⟨_,e⟩|⟨n,_⟩)
    · exact e
    exact False.elim (n h)
  exact fun e => .inl ⟨fun t => noLt (weak h) t,e⟩

theorem right_of (h : lt b x) : Choices b (rat x).L (rat x).U y ↔ y=one := by
  constructor
  · rintro (⟨n,_⟩|⟨_,e⟩)
    · exact False.elim (n h)
    exact e
  exact fun e => .inr ⟨fun t => noLt (weak h) t,e⟩

theorem both_at (b : Value) : Choices b (rat b).L (rat b).U zero ∧ Choices b (rat b).L (rat b).U one :=
  ⟨.inl ⟨fun h => noLt (refl _) h,rfl⟩,.inr ⟨fun h => noLt (refl _) h,rfl⟩⟩

#print axioms left_of
#print axioms right_of
#print axioms both_at

theorem sound (mark : patch b r s L U p q l u) (tag : Choices b L U y) :
    le l y ∧ le y u := by
  have zo : le zero one := weak (positive 0)
  rcases mark with ⟨lp,uq,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩⟩
  · rcases tag with ⟨_,rfl⟩|⟨n,_⟩
    · exact ⟨refl _,refl _⟩
    exact False.elim (n uq)
  · rcases tag with ⟨n,_⟩|⟨_,rfl⟩
    · exact False.elim (n lp)
    exact ⟨refl _,refl _⟩
  rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨refl _,zo⟩
  exact ⟨zo,refl _⟩

def below (b x l : Value) := l=zero ∨ (l=one ∧ lt b x)
def above (b x u : Value) := u=one ∨ (u=zero ∧ lt x b)
def weakLo (b x l : Value) := l=zero ∨ (l=one ∧ le b x)
def weakHi (b x u : Value) := u=one ∨ (u=zero ∧ le x b)

def total (a b c : Value) := add (area a b zero) (area b c one)

private theorem refTrace (ab : le a b) (bc : le b c) :
    Trace (weakLo b) a c (total a b c) ∧ Trace (weakHi b) a c (total a b c) :=
  ⟨.join (.leaf ab (fun _ _ _ => .inl rfl)) (.leaf bc (fun _ h _ => .inr ⟨rfl,h⟩)),
   .join (.leaf ab (fun _ _ h => .inr ⟨rfl,h⟩)) (.leaf bc (fun _ _ _ => .inl rfl))⟩

private theorem crossLo (b x l u : Value) (p : below b x l) (q : weakHi b x u) : le l u := by
  rcases p with rfl|⟨rfl,h⟩ <;> rcases q with rfl|⟨rfl,g⟩
  · exact weak (positive 0)
  · exact refl _
  · exact refl _
  exact False.elim (noLt g h)

private theorem crossHi (b x l u : Value) (p : weakLo b x l) (q : above b x u) : le l u := by
  rcases p with rfl|⟨rfl,h⟩ <;> rcases q with rfl|⟨rfl,g⟩
  · exact weak (positive 0)
  · exact refl _
  · exact refl _
  exact False.elim (noLt h g)

theorem trace (rb : lt r b) (bs : lt b s)
    (e : Sum (patch b r s) a c k x y l u) :
    Trace (below b) x y l ∧ Trace (above b) x y u ∧
    Trace (above s) x y l ∧ Trace (below r) x y u := by
  induction e with
  | leaf _ xy _ _ _ _ _ tag px yq _ _ =>
    rcases tag with ⟨_,_,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩⟩
    · exact ⟨.leaf xy (fun _ _ _ => .inl rfl),.leaf xy (fun _ _ h => .inr ⟨rfl,tl h yq⟩),
        .leaf xy (fun _ _ h => .inr ⟨rfl,tt (tl h yq) (weak bs)⟩),.leaf xy (fun _ _ _ => .inl rfl)⟩
    · exact ⟨.leaf xy (fun _ h _ => .inr ⟨rfl,tt px h⟩),.leaf xy (fun _ _ _ => .inl rfl),
        .leaf xy (fun _ _ _ => .inl rfl),.leaf xy (fun _ h _ => .inr ⟨rfl,tt rb (trans (weak px) h)⟩)⟩
    exact ⟨.leaf xy (fun _ _ _ => .inl rfl),.leaf xy (fun _ _ _ => .inl rfl),
      .leaf xy (fun _ _ h => .inr ⟨rfl,tl h yq⟩),.leaf xy (fun _ h _ => .inr ⟨rfl,tt px h⟩)⟩
  | join _ _ e f =>
    exact ⟨.join e.1 f.1,.join e.2.1 f.2.1,.join e.2.2.1 f.2.2.1,.join e.2.2.2 f.2.2.2⟩

#print axioms covers
#print axioms sound
#print axioms trace
private theorem plus0 (x y : Value) (z : y.v=0) : Same (add x y) x := by
  unfold Same
  dsimp only [add, AdjacentSplice.plus]
  rw [z,zeroTimes,Int.add_zero,slide,timesComm y.d]


theorem value (a b c : Value) : Same (total a b c) (area b c one) := by
  unfold total
  rw [sym]
  exact plus0 _ _ (show delta b a * 0=0 from by rw [timesComm,zeroTimes])

theorem bounds (ar : le a r) (rb : lt r b) (bs : lt b s) (sc : le s c)
    (e : Sum (patch b r s) a c k a c l u) :
    le (area s c one) l ∧ le l (area b c one) ∧ le (area b c one) u ∧ le u (area r c one) := by
  obtain ⟨h,g,f,t⟩ := trace rb bs e
  have ab := trans ar (weak rb)
  have bc := trans (weak bs) sc
  obtain ⟨lo,hi⟩ := refTrace ab bc
  exact ⟨trans (asle (show Same _ _ from (value a s c).symm))
      (compare (crossHi s) (refTrace (trans ab (weak bs)) sc).1 f),
    trans (compare (crossLo b) h hi) (asle (value a b c)),
    trans (asle (show Same _ _ from (value a b c).symm)) (compare (crossHi b) lo g),
    trans (compare (crossLo r) t (refTrace ar (trans (weak rb) bc)).2) (asle (value a r c))⟩

theorem precise (ar : le a r) (rb : lt r b) (bs : lt b s) (sc : le s c)
    (hj : 0<j) (tight : ¬Sep j r s) (e : Sum (patch b r s) a c k a c l u) :
    le l (area b c one) ∧ le (area b c one) u ∧ ¬Sep j l u := by
  obtain ⟨f,g,h,t⟩ := bounds ar rb bs sc e
  refine ⟨g,h,?_⟩
  intro bad
  have w := CutMesh.right hj t (CutMesh.left hj f bad)
  have move := asle (show Same _ _ from (GaugeLedger.telescope r s c one).symm)
  have z : Same (add (area r s zero) (area s c one)) (area s c one) := by
    rw [sym]
    exact plus0 _ _ (show delta s r * 0=0 from by rw [timesComm,zeroTimes])
  have v := (shiftSep _ _ _ _).mp (CutMesh.left hj (asle z) (CutMesh.right hj move w))
  have d : delta one zero=1 := rfl
  exact BoundedSeam.small (trans (weak rb) (weak bs)) tight
    (show j*delta one zero≤j from by rw [d,timesComm,Int.one_mul];exact refl _) v

#print axioms value
#print axioms bounds
#print axioms precise

open GaugeBar (Child)
open RelationalTail (mid)
-- Bisection estimates adapted from GaugeBar; a fixed mesh needs no bar.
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

private def Wide (k w : Int) (x y : Value) :=
  w*(x.d*y.d) ≤ k*(y.v*x.d-x.v*y.d)

private theorem grow {k w : Int} (p : 0<w) (c : Child x y u v)
    (s : Wide k w u v) : Wide k (w+1) x y := by
  have d := rightScale (mulPos x.pos y.pos) (orderJoin (refl w) (show 1≤w from p))
  apply tri d
  have eq : w+w=w*2 := by
    change w+w=w*(1+1)
    rw [distribute,timesComm w 1,Int.one_mul]
  rw [eq,slide]
  rcases c with ⟨m,o⟩|⟨m,o⟩ <;> rw [m,o] at s
  · have e : x.v*(2*(x.d*y.d))=x.d*(x.v*y.d)+x.d*(x.v*y.d) := by
      rw [switch x.v 2,switch x.v x.d]
      change (1+1:Int)*_ = _
      rw [distributeLeft,Int.one_mul]
    dsimp only [Wide,mid] at s
    rw [e,timesComm (_+_) x.d,distribute x.d,←subJoin,diag,comm 0,Int.add_zero,
        ←timesSub,switch k x.d,switch w x.d] at s
    exact unscale x.pos s
  · have e : y.v*(2*(x.d*y.d))=y.d*(y.v*x.d)+y.d*(y.v*x.d) := by
      rw [switch y.v 2,timesComm x.d y.d,switch y.v y.d]
      change (1+1:Int)*_ = _
      rw [distributeLeft,Int.one_mul]
    dsimp only [Wide,mid] at s
    rw [e,timesComm (_+_) y.d,distribute y.d,←subJoin,diag,Int.add_zero,
        ←timesSub,switch k y.d,timesComm _ y.d,switch w y.d] at s
    exact unscale y.pos s


private theorem shrink (x y : Value) (k : Int) : ∃ n : Nat, ¬Wide k (Int.ofNat n+1) x y := by
  let B := k*(y.v*x.d-x.v*y.d)
  by_cases p : 0<B
  · obtain ⟨i,e⟩ := oneRep p
    refine ⟨i+1,fun bad => ?_⟩
    have h := scale (positive (i+1)) (show 1≤x.d*y.d from mulPos x.pos y.pos)
    rw [timesComm _ 1,Int.one_mul] at h
    have q : Int.ofNat (i+1)+1≤B := tri h bad
    rw [←e] at q
    exact noLt (refl _) q
  refine ⟨0,fun bad => ?_⟩
  change 1*(x.d*y.d)≤B at bad
  rw [Int.one_mul] at bad
  exact p (tri (mulPos x.pos y.pos) bad)

theorem mesh (xy : le x y) (k : Int) (Q : Value → Value → Prop)
    (part : ∀ z t, le x z → le z t → le t y → ¬Sep k z t → Q z t)
    (merge : ∀ u v w, Q u v → Q v w → Q u w) : Q x y := by
  have step (n : Nat) (z t : Value) (xz : le x z) (zt : le z t) (ty : le t y)
      (bound : ¬Wide k (Int.ofNat n+1) z t) : Q z t := by
    induction n generalizing z t with
    | zero =>
      apply part z t xz zt ty
      intro e
      apply bound
      change 1*(z.d*t.d)≤_
      rw [Int.one_mul]
      exact e
    | succ n ih =>
      obtain ⟨zm,mt⟩ := halves zt
      exact merge _ _ _ (ih _ _ xz zm (trans mt ty) (fun e =>
        bound (grow (positive n) (.inl ⟨rfl,rfl⟩) e)))
        (ih _ _ (trans xz zm) mt ty (fun e =>
        bound (grow (positive n) (.inr ⟨rfl,rfl⟩) e)))
  obtain ⟨n,h⟩ := shrink x y k
  exact step n x y (refl _) xy (refl _) h

private theorem fill (ax : le a x) (xy : le x y) (yc : le y c) (px : lt p x) (yq : lt y q)
    (tag : ∀ z, lt p z → lt z q → ∃ m n, patch b r s (rat z).L (rat z).U p q m n) (k : Int) :
    ∃ l u, Sum (patch b r s) a c k x y l u := by
  apply mesh xy k (fun z t => ∃ l u, Sum (patch b r s) a c k z t l u)
  · intro z t xz zt ty h
    obtain ⟨m,n,f⟩ := tag z (tt px xz) (tl (trans zt ty) yq)
    exact ⟨_,_,.leaf (trans ax xz) zt (trans ty yc) h (rat z).core
      (fun _ g => tt g (trans ax xz)) (fun _ g => tl (trans zt (trans ty yc)) g) f
      (tt px xz) (tl ty yq) (fun e => noLt (refl _) e) (fun e => noLt zt e)⟩
  rintro _ _ _ ⟨_,_,e⟩ ⟨_,_,f⟩
  exact ⟨_,_,.join e f⟩

theorem supply (ar : le a r) (rb : lt r b) (bs : lt b s) (sc : le s c) (k : Int) :
    ∃ l u, Sum (patch b r s) a c k a c l u := by
  obtain ⟨x,rx,xb⟩ := (rat b).core.left r rb
  obtain ⟨y,ys,by'⟩ := (rat b).core.right s bs
  obtain ⟨p,pa⟩ := (rat a).left
  obtain ⟨q,cq⟩ := (rat c).right
  have ax := trans ar (weak rx)
  have xy := trans (weak xb) (weak by')
  have yc := trans (weak ys) sc
  obtain ⟨_,_,f⟩ := fill (b:=b) (r:=r) (s:=s) (refl _) ax (trans xy yc) pa xb
    (fun _ h g => ⟨zero,zero,h,g,.inl ⟨rfl,rfl,rfl⟩⟩) k
  obtain ⟨_,_,g⟩ := fill (b:=b) (r:=r) (s:=s) ax xy yc rx ys
    (fun _ h g => ⟨zero,one,h,g,.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩) k
  obtain ⟨_,_,t⟩ := fill (b:=b) (r:=r) (s:=s) (trans ax xy) yc (refl _) by' cq
    (fun _ h g => ⟨one,one,h,g,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩) k
  exact ⟨_,_,.join f (.join g t)⟩

#print axioms mesh
#print axioms supply

def rounds (a b c r s : Value) := le a r ∧ lt r b ∧ lt b s ∧ le s c

theorem uniform (ab : lt a b) (bc : lt b c) (hj : 0<j) :
    ∃ r s, rounds a b c r s ∧ ∀ k : Int,
      (∃ l u, Sum (patch b r s) a c k a c l u) ∧
      ∀ l u, Sum (patch b r s) a c k a c l u →
        le l (area b c one) ∧ le (area b c one) u ∧ ¬Sep j l u := by
  obtain ⟨x,y,xb,by',w⟩ := CutMesh.narrow (rat b).core ab bc hj
  obtain ⟨r,ar,xr,rb⟩ : ∃ r, le a r ∧ le x r ∧ lt r b := by
    by_cases e : x.v*a.d<a.v*x.d
    · exact ⟨a,refl _,weak e,ab⟩
    exact ⟨x,order e,refl _,xb⟩
  obtain ⟨s,sc,sy,bs⟩ : ∃ s, le s c ∧ le s y ∧ lt b s := by
    by_cases e : y.v*c.d<c.v*y.d
    · exact ⟨y,weak e,refl _,by'⟩
    exact ⟨c,refl _,order e,bc⟩
  have z : ¬Sep j r s := fun bad => w (CutMesh.left hj xr (CutMesh.right hj sy bad))
  exact ⟨r,s,⟨ar,rb,bs,sc⟩,fun k => ⟨supply ar rb bs sc k,fun _ _ e => precise ar rb bs sc hj z e⟩⟩

def low (a b c : Value) (k : Int) (p : Value) := ∃ r s, rounds a b c r s ∧
    ∀ l u, Sum (patch b r s) a c k a c l u → lt p l
def high (a b c : Value) (k : Int) (p : Value) := ∃ r s, rounds a b c r s ∧
    ∀ l u, Sum (patch b r s) a c k a c l u → lt u p

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

theorem exact_cut (ab : lt a b) (bc : lt b c) (k : Int) (p : Value) :
    (low a b c k p ↔ lt p (area b c one)) ∧ (high a b c k p ↔ lt (area b c one) p) := by
  constructor
  · constructor
    · rintro ⟨r,s,⟨ar,rb,bs,sc⟩,g⟩
      obtain ⟨l,u,f⟩ := supply ar rb bs sc k
      exact tt (g _ _ f) (bounds ar rb bs sc f).2.1
    intro h
    have hj := mulPos p.pos (area b c one).pos
    obtain ⟨r,s,d,g⟩ := uniform ab bc hj
    refine ⟨r,s,d,?_⟩
    intro l u f
    obtain ⟨_,q,n⟩ := (g k).2 _ _ f
    by_cases e : p.v*l.d<l.v*p.d
    · exact e
    exact False.elim (n (CutMesh.left hj (order e) (CutMesh.right hj q (gapSep h))))
  constructor
  · rintro ⟨r,s,⟨ar,rb,bs,sc⟩,g⟩
    obtain ⟨l,u,f⟩ := supply ar rb bs sc k
    exact tl (bounds ar rb bs sc f).2.2.1 (g _ _ f)
  intro h
  have hj := mulPos (area b c one).pos p.pos
  obtain ⟨r,s,d,g⟩ := uniform ab bc hj
  refine ⟨r,s,d,?_⟩
  intro l u f
  obtain ⟨q,_,n⟩ := (g k).2 _ _ f
  by_cases e : u.v*p.d<p.v*u.d
  · exact e
  exact False.elim (n (CutMesh.left hj q (CutMesh.right hj (order e) (gapSep h))))

#print axioms uniform
#print axioms exact_cut
end JumpBand
