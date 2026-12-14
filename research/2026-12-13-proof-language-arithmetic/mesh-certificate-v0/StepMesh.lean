import JumpBand
import RealLinear
set_option autoImplicit false
namespace StepMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open IntrinsicGauge (Sum)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

-- Rational order arithmetic from IntrinsicGauge.
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]


private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)



private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h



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

private theorem scaleLe (xy : le x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*u.d) ≤ delta y x * (u.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q



open JumpBand (patch zero one rounds precise)
open RealLinear (mul)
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

private theorem joinNear (e : ¬Sep (2*k) x y) (f : ¬Sep (2*k) v w) :
    ¬Sep k (add x v) (add y w) := by
  intro h
  rcases RelationalTail.split h (add y v) with z|z
  · exact e ((shiftSep _ _ _ _).mp z)
  rw [sym y v,sym y w] at z
  exact f ((shiftSep _ _ _ _).mp z)


-- A single rational subdivision tree. Every strict subcell may have
-- its own denominator; tags and jump observations may vary independently.
inductive Grid (k : Int) : Value → Value → Type where
  | leaf {x y} : le x y → ¬Sep k x y → Grid k x y
  | join {x y z} : Grid k x y → Grid k y z → Grid k x z

theorem ordered (grid : Grid k x y) : le x y := by
  induction grid with
  | leaf h _ => exact h
  | join _ _ e f => exact trans e f

theorem supply (xy : le x y) (k : Int) : Nonempty (Grid k x y) :=
  JumpBand.mesh xy k (fun x y => Nonempty (Grid k x y))
    (fun _ _ _ h _ f => ⟨.leaf h f⟩)
    (fun _ _ _ ⟨e⟩ ⟨f⟩ => ⟨.join e f⟩)

def Allowed (b x y v : Value) :=
  le zero v ∧ le v one ∧ (lt y b → v=zero) ∧ (lt b x → v=one)

inductive Read (b : Value) : {x y : Value} → Grid k x y → Value → Prop where
  | leaf {x y v : Value} {h : le x y} {e : ¬Sep k x y} :
    Allowed b x y v → Read b (Grid.leaf h e) (area x y v)
  | join {x y z l u : Value} {g : Grid k x y} {t : Grid k y z} :
    Read b g l → Read b t u → Read b (Grid.join g t) (add l u)

theorem tag (d : Core L U) (nx : ¬U x) (ny : ¬L y)
    (h : JumpBand.Choices b L U v) : Allowed b x y v := by
  have zo : le zero one := weak (positive 0)
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact ⟨refl _,zo,fun _ => rfl,fun bx => False.elim ((d.locate _ _ bx).elim n nx)⟩
  exact ⟨zo,refl _,fun yb => False.elim ((d.locate _ _ yb).elim ny n),fun _ => rfl⟩

theorem readable (b : Value) (grid : Grid k x y) : ∃ v, Read b grid v := by
  induction grid with
  | @leaf x y h e =>
    by_cases t : b.v*x.d<x.v*b.d
    · exact ⟨_,.leaf (tag (b:=b) (rat x).core (fun p => noLt (refl _) p) (fun p => noLt h p)
        ((JumpBand.right_of t).mpr rfl))⟩
    exact ⟨_,.leaf (tag (b:=b) (rat x).core (fun p => noLt (refl _) p) (fun p => noLt h p)
        (.inl ⟨t,rfl⟩))⟩
  | join _ _ e f =>
    obtain ⟨_,i⟩ := e
    obtain ⟨_,j⟩ := f
    exact ⟨_,.join i j⟩

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

theorem bracket {grid : Grid k x y} (h : Read b grid z) (ax : le a x) (yc : le y c)
    (hk : 0<k) (g : Sep k r b) (f : Sep k b s) :
    ∃ l u, Sum (patch b r s) a c k x y l u ∧ le l z ∧ le z u := by
  induction h with
  | @leaf x y v xy m e =>
    have d := (rat x).core
    have lo : ∀ t, lt t a → (rat x).L t := fun _ t => tt t ax
    have hi : ∀ t, lt c t → (rat x).U t := fun _ t => tl (trans xy yc) t
    have nx : ¬(rat x).U x := fun bad => noLt (refl _) bad
    have ny : ¬(rat x).L y := fun bad => noLt xy bad
    by_cases yb : y.v*b.d<b.v*y.d
    · obtain ⟨p,px⟩ := (rat x).left
      rw [e.2.2.1 yb]
      exact ⟨_,_,.leaf ax xy yc m d lo hi ⟨px,tl xy yb,.inl ⟨rfl,rfl,rfl⟩⟩ px yb nx ny,refl _,refl _⟩
    by_cases bx : b.v*x.d<x.v*b.d
    · obtain ⟨q,yq⟩ := (rat y).right
      rw [e.2.2.2 bx]
      exact ⟨_,_,.leaf ax xy yc m d lo hi ⟨bx,tl xy yq,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩ bx yq nx ny,refl _,refl _⟩
    have rx : lt r x := by
      by_cases t : r.v*x.d<x.v*r.d
      · exact t
      exact False.elim (m (CutMesh.left hk (order t) (CutMesh.right hk (order yb) g)))
    have ys : lt y s := by
      by_cases t : y.v*s.d<s.v*y.d
      · exact t
      exact False.elim (m (CutMesh.left hk (order bx) (CutMesh.right hk (order t) f)))
    exact ⟨_,_,.leaf ax xy yc m d lo hi ⟨rx,tl xy ys,.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩ rx ys nx ny,
      scaleLe xy e.1,scaleLe xy e.2.1⟩
  | @join x y z l u g t _ _ left right =>
    obtain ⟨_,_,i,il,iu⟩ := left ax (trans (ordered t) yc)
    obtain ⟨_,_,j,jl,ju⟩ := right (trans ax (ordered g)) yc
    exact ⟨_,_,.join i j,both il jl,both iu ju⟩

#print axioms supply
#print axioms tag
#print axioms readable
#print axioms bracket

open MovingWindow (Near)
open GaugeBalls (low high)

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

theorem strip (ab : lt a b) (bc : lt b c)
    (hk : 0<k) (ik : a.d*b.d≤k) (jk : b.d*c.d≤k) (n : 2*j<k) :
    rounds a b c (low b k hk) (high b k hk) ∧
    Sep k (low b k hk) b ∧ Sep k b (high b k hk) ∧ ¬Sep j (low b k hk) (high b k hk) := by
  have re (x : Value) : ¬Sep k x x := fun e => noLt (refl _) (RelationalTail.pos hk e)
  obtain ⟨rb,bs⟩ := (GaugeBalls.interval (t:=b) hk).mpr (And.intro (re b) (re b))
  have left : Sep k (low b k hk) b := by
    by_cases h : (low b k hk).d*b.d≤k*(b.v*(low b k hk).d-(low b k hk).v*b.d)
    · exact h
    have q := (GaugeBalls.interval (t:=b) hk).mpr (And.intro h
      (fun bad => noLt (weak rb) (RelationalTail.pos hk bad)))
    exact False.elim (noLt (refl _) q.1)
  have right : Sep k b (high b k hk) := by
    by_cases h : b.d*(high b k hk).d≤k*((high b k hk).v*b.d-b.v*(high b k hk).d)
    · exact h
    have q := (GaugeBalls.interval (t:=b) (x:=high b k hk) hk).mpr (And.intro
      (fun bad => noLt (weak bs) (RelationalTail.pos hk bad)) h)
    exact False.elim (noLt (refl _) q.2)
  have ar : le a (low b k hk) := by
    apply order
    intro bad
    have q := (GaugeBalls.interval (t:=b) hk).mp ⟨bad,tt ab (weak bs)⟩
    exact q.1 (promote (mulPos a.pos b.pos) ik (gapSep ab))
  have sc : le (high b k hk) c := by
    apply order
    intro bad
    have q := (GaugeBalls.interval (t:=b) hk).mp ⟨tt rb (weak bc),bad⟩
    exact q.2 (promote (mulPos b.pos c.pos) jk (gapSep bc))
  refine ⟨⟨ar,rb,bs,sc⟩,left,right,?_⟩
  intro bad
  have e : k*b.v+b.d-(k*b.v-b.d)=2*b.d := by
    change _=(1+1)*b.d
    rw [distributeLeft,Int.one_mul,Int.sub_eq_add_neg,diff,comm _ b.d,asc,
      Int.sub_eq_add_neg,comm b.d (-_),←asc (k*b.v),inverse,comm 0,Int.add_zero]
  dsimp only [RelationalTail.Sep,low,high] at bad
  rw [←subTimes,e] at bad
  apply noLt _ n
  apply unscale (mulPos b.pos (mulPos hk b.pos))
  simp only [slide,timesComm,switch] at bad ⊢
  exact bad

#print axioms strip

theorem jump {grid : Grid k a c} (ab : lt a b) (bc : lt b c)
    (hj : 0<j) (ik : a.d*b.d≤k) (jk : b.d*c.d≤k) (n : 2*j<k)
    (e : Read b grid z) : Near j z (area b c one) := by
  have hk := tri (mulPos a.pos b.pos) ik
  obtain ⟨⟨ar,rb,bs,sc⟩,g,f,t⟩ := strip ab bc hk ik jk n
  obtain ⟨l,u,d,lo,hi⟩ := bracket e (refl _) (refl _) hk g f
  obtain ⟨p,q,h⟩ := precise ar rb bs sc hj t d
  exact ⟨fun bad => h (CutMesh.left hj lo (CutMesh.right hj q bad)),
    fun bad => h (CutMesh.left hj p (CutMesh.right hj hi bad))⟩

private theorem move (h : Sep j (mul t x) (mul t y)) : Sep (j*t.v) x y := by
  have w := rightScale (mulPos x.pos y.pos) (show 1≤t.d from t.pos)
  rw [Int.one_mul] at w
  apply tri w
  apply unscale t.pos
  dsimp only [RelationalTail.Sep,mul] at h ⊢
  simp only [timesSub,subTimes,slide,timesComm,switch] at h ⊢
  exact h

private theorem extend (p : j≤i) (q : -j≤i) (h : Sep j x y) :
    Sep i x y ∨ Sep i y x := by
  by_cases e : x.v*y.d<y.v*x.d
  · exact .inl (tri h (rightScale ((gap _ _).mp e) p))
  by_cases f : y.v*x.d<x.v*y.d
  · have m := rightScale ((gap _ _).mp f) q
    rw [timesComm (-j),timesNeg,timesComm _ j,←timesNeg,diff] at m
    unfold RelationalTail.Sep
    rw [timesComm y.d]
    exact .inr (tri h m)
  have eq := anti (order e) (order f)
  unfold RelationalTail.Sep at h
  rw [eq,diag,timesComm j,zeroTimes] at h
  exact False.elim (noLt h (mulPos x.pos y.pos))

theorem amplify (p : j*t.v≤i) (q : -(j*t.v)≤i) (d : Near i x y) :
    Near j (mul t x) (mul t y) :=
  ⟨fun bad => (extend p q (move bad)).elim d.1 d.2,
    fun bad => (extend p q (move bad)).elim d.2 d.1⟩

#print axioms jump
#print axioms amplify

def flat : {x y : Value} → Grid k x y → Value → Value
  | x,y,.leaf _ _,t => area x y t
  | _,_,.join g h,t => add (flat g t) (flat h t)

private theorem flat_eq (g : Grid k x y) (t : Value) :
    le (flat g t) (area x y t) ∧ le (area x y t) (flat g t) := by
  induction g with
  | leaf _ _ => exact ⟨refl _,refl _⟩
  | @join x m y g h i j =>
    have h' := GaugeLedger.telescope x m y t
    exact ⟨trans (both i.1 j.1) (asle h'),trans (asle (show Same _ _ from h'.symm)) (both i.2 j.2)⟩

inductive Step (a c : Value) where
  | base (t : Value)
  | rise (b : Value) (ab : lt a b) (bc : lt b c)
  | plus (f g : Step a c)
  | times (t : Value) (f : Step a c)

def total : Step a c → Value
  | .base t => area a c t
  | .rise b _ _ => area b c one
  | .plus f g => add (total f) (total g)
  | .times t f => mul t (total f)

-- Repeated occurrences may use independent allowed readings at a seam.
inductive Sample (grid : Grid k a c) : Step a c → Value → Prop where
  | base (t : Value) : Sample grid (.base t) (flat grid t)
  | rise {b z : Value} {ab : lt a b} {bc : lt b c} :
      Read b grid z → Sample grid (.rise b ab bc) z
  | plus {f g : Step a c} {u v : Value} :
      Sample grid f u → Sample grid g v → Sample grid (.plus f g) (add u v)
  | times (t : Value) {f : Step a c} {u : Value} :
      Sample grid f u → Sample grid (.times t f) (mul t u)

theorem supplied (grid : Grid k a c) (f : Step a c) : ∃ v, Sample grid f v := by
  induction f with
  | base t => exact ⟨_,.base t⟩
  | rise b _ _ =>
    obtain ⟨_,h⟩ := readable b grid
    exact ⟨_,.rise h⟩
  | plus _ _ e f =>
    obtain ⟨_,h⟩ := e
    obtain ⟨_,g⟩ := f
    exact ⟨_,.plus h g⟩
  | times t _ e =>
    obtain ⟨_,h⟩ := e
    exact ⟨_,.times t h⟩

def top (i j : Int) := if i<j then j else i

private theorem caps (i j : Int) : i≤top i j ∧ j≤top i j := by
  unfold top
  by_cases e : i<j
  · rw [if_pos e];exact ⟨weak e,refl _⟩
  rw [if_neg e];exact ⟨refl _,order e⟩

-- A sufficient integer threshold; neither reduced fractions nor sorted seams required.
def budget : Step a c → Int → Int
  | .base _,_ => 1
  | .rise b _ _,j => top (top (a.d*b.d) (b.d*c.d)) (2*j+1)
  | .plus f g,j => top (budget f (2*j)) (budget g (2*j))
  | .times t f,j => budget f (top 1 (top (j*t.v) (-(j*t.v))))

theorem uniform {G : Grid k a c} {F : Step a c}
    (h : Sample G F z) (hj : 0<j) (fine : budget F j ≤ k) : Near j z (total F) := by
  induction h generalizing j with
  | base t =>
    obtain ⟨f,g⟩ := flat_eq G t
    exact ⟨fun e => noLt g (RelationalTail.pos hj e),fun e => noLt f (RelationalTail.pos hj e)⟩
  | @rise b z ab bc e =>
    have i := caps (a.d*b.d) (b.d*c.d)
    have u := caps (top (a.d*b.d) (b.d*c.d)) (2*j+1)
    exact jump ab bc hj (tri i.1 (tri u.1 fine)) (tri i.2 (tri u.1 fine)) (tri u.2 fine) e
  | @plus f g u v _ _ left right =>
    have p := caps (budget f (2*j)) (budget g (2*j))
    have w := mulPos (positive 1) hj
    obtain ⟨a1,b1⟩ := left w (tri p.1 fine)
    obtain ⟨a2,b2⟩ := right w (tri p.2 fine)
    exact ⟨joinNear a1 a2,joinNear b1 b2⟩
  | times t _ ih =>
    have p := caps (j*t.v) (-(j*t.v))
    have w := caps 1 (top (j*t.v) (-(j*t.v)))
    exact amplify (tri p.1 w.2) (tri p.2 w.2) (ih w.1 fine)

#print axioms supplied
#print axioms uniform

def eventual (F : Step a c) (P : Value → Prop) :=
  ∃ K, ∀ k : Int, K≤k → ∀ g : Grid k a c, ∀ v, Sample g F v → P v

-- Strict tests have a fixed positive margin, not just eventual pointwise signs.
theorem exact_cut (ac : le a c) (F : Step a c) (p : Value) :
    ((∃ q, lt p q ∧ eventual F (fun z => lt q z)) ↔ lt p (total F)) ∧
    ((∃ q, lt q p ∧ eventual F (fun z => lt z q)) ↔ lt (total F) p) := by
  have witness {K : Int} {P : Value → Prop} (e : ∀ k : Int, K≤k → ∀ g : Grid k a c, ∀ v, Sample g F v → P v)
      {i : Int} (hi : 0<i) : ∃ z, P z ∧ Near i z (total F) := by
    obtain ⟨G⟩ := supply ac (top K (budget F i))
    obtain ⟨z,h⟩ := supplied G F
    have t := caps K (budget F i)
    exact ⟨z,e _ t.1 _ _ h,uniform h hi t.2⟩
  constructor
  · constructor
    · rintro ⟨q,pq,K,e⟩
      have hi := mulPos p.pos q.pos
      obtain ⟨z,qz,_,r⟩ := witness e hi
      by_cases bad : p.v*(total F).d<(total F).v*p.d
      · exact bad
      exact False.elim (r (CutMesh.left hi (order bad) (CutMesh.right hi (weak qz) (gapSep pq))))
    intro h
    obtain ⟨q,pq,qf⟩ := (rat (total F)).core.left _ h
    have hi := mulPos q.pos (total F).pos
    refine ⟨q,pq,budget F (q.d*(total F).d),?_⟩
    intro k fk G z s
    by_cases good : q.v*z.d<z.v*q.d
    · exact good
    exact False.elim ((uniform s hi fk).1 (CutMesh.left hi (order good) (gapSep qf)))
  constructor
  · rintro ⟨q,qp,K,e⟩
    have hi := mulPos q.pos p.pos
    obtain ⟨z,zq,r,_⟩ := witness e hi
    by_cases bad : (total F).v*p.d<p.v*(total F).d
    · exact bad
    exact False.elim (r (CutMesh.left hi (weak zq) (CutMesh.right hi (order bad) (gapSep qp))))
  intro h
  obtain ⟨q,qp,fq⟩ := (rat (total F)).core.right _ h
  have hi := mulPos (total F).pos q.pos
  refine ⟨q,qp,budget F ((total F).d*q.d),?_⟩
  intro k fk G z s
  by_cases good : z.v*q.d<q.v*z.d
  · exact good
  exact False.elim ((uniform s hi fk).2 (CutMesh.right hi (order good) (gapSep fq)))

#print axioms exact_cut
end StepMesh
