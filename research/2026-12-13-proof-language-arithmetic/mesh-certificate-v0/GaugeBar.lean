import GaugeCompact
set_option autoImplicit false
namespace GaugeBar
open ModulusZone (Value)
open RelationalTail (Sep mid)
open SignedOrderCore PairArithmetic GaugeConnectivity GaugeSupremum
open WindowSlope (le)
open CutAudit (lt Core)
variable {a b x y z u v : Value} {R : Value → Nat → Prop} {n : Nat}

def Child (x y u v : Value) :=
  (u=x ∧ v=mid x y) ∨ (u=mid x y ∧ v=y)

def Branch (a b : Value) (l r : Nat → Value) :=
  l 0=a ∧ r 0=b ∧ ∀ i, Child (l i) (r i) (l (i+1)) (r (i+1))

-- Binary bar induction specifically on the rational bisection tree.
-- No gauge, real numbers, compactness conclusions or order tests in the rule.
def Bar (a b : Value) :=
  ∀ Q : Value → Value → Prop,
    (∀ x y, Q x (mid x y) → Q (mid x y) y → Q x y) →
    (∀ l r, Branch a b l r → ∃ i, Q (l i) (r i)) → Q a b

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

private theorem depth (h : Branch a b l r) {k w : Int} (i : Nat)
    (p : 0<w) (s : Wide k w (l i) (r i)) : Wide k (w+Int.ofNat i) a b := by
  induction i generalizing w with
  | zero => rw [h.1,h.2.1] at s;change Wide k (w+0) a b;rw [Int.add_zero];exact s
  | succ i ih =>
    have wp : 0<w+1 := weakStrict (weak p) (show w<w+1 from refl _)
    have q := ih wp (grow p (h.2.2 i) s)
    rw [asc,comm 1] at q
    exact q

theorem narrow (h : Branch a b l r) (k : Int) : ∃ i, ¬Sep k (l i) (r i) := by
  let B := k*(b.v*a.d-a.v*b.d)
  by_cases hB : 0<B
  · obtain ⟨i,eq⟩ := oneRep hB
    refine ⟨i+1,fun s => ?_⟩
    have d : Wide k 1 (l (i+1)) (r (i+1)) := by unfold Wide; rw [Int.one_mul];exact s
    have q := depth h (i+1) (show (0:Int)<1 from positive 0) d
    have g := scale (positive i) (show 1≤a.d*b.d from mulPos a.pos b.pos)
    rw [timesComm _ 1,Int.one_mul] at g
    have o : Int.ofNat (i+1)+1≤B := by
      unfold Wide at q
      rw [distributeLeft,Int.one_mul,comm] at q
      exact tri (orderJoin g (show 1≤a.d*b.d from mulPos a.pos b.pos)) q
    rw [←eq] at o
    exact noLt (refl B) o
  refine ⟨0,fun s => ?_⟩
  rw [h.1,h.2.1] at s
  exact hB (tri (mulPos a.pos b.pos) s)

def Left (l : Nat → Value) (x : Value) := ∃ i, lt x (l i)
def Right (r : Nat → Value) (x : Value) := ∃ i, lt (r i) x

theorem cut (h : Branch a b l r) (ab : le a b) : Core (Left l) (Right r) := by
  constructor
  · rintro x ⟨i,ix⟩ ⟨j,jx⟩
    have p := (nested h ab (Nat.le_add_right i j)).1
    have q := (nested h ab (Nat.le_add_left j i)).2
    exact noLt (tr p (tr (bounds h ab _) q)) (tt jx (weak ix))
  · intro x y xy
    let k := x.d*y.d
    have kp : 0<k := mulPos x.pos y.pos
    obtain ⟨i,e⟩ := narrow h k
    by_cases g : x.v*(l i).d<(l i).v*x.d
    · exact .inl ⟨i,g⟩
    by_cases f : (r i).v*y.d<y.v*(r i).d
    · exact .inr ⟨i,f⟩
    apply False.elim
    apply e
    have s : Sep k x y := by
      have j := scale kp (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp xy)
      rw [timesComm _ 1,Int.one_mul] at j
      exact j
    have t : Sep k (l i) y := by
      have p := scale (l i).pos s
      have q := scale (mulPos kp y.pos) (order g)
      unfold RelationalTail.Sep
      apply unscale x.pos
      simp only [timesSub,slide,timesComm,switch] at p q ⊢
      exact tri p (orderJoin (refl _) (negOrder q))
    have p := scale (r i).pos t
    have q := scale (mulPos kp (l i).pos) (order f)
    unfold RelationalTail.Sep
    apply unscale y.pos
    simp only [timesSub,slide,timesComm,switch] at p q ⊢
    exact tri p (orderJoin q (refl _))
  · rintro x ⟨i,e⟩
    obtain ⟨p,q⟩ := middle e
    exact ⟨_,p,i,q⟩
  · rintro x ⟨i,e⟩
    obtain ⟨p,q⟩ := middle e
    exact ⟨_,q,i,p⟩

theorem hit (ab : le a b) (c : Charts a b R n) (h : Branch a b l r) :
    ∃ i, Patch a b R n (l i) (r i) := by
  obtain ⟨p,q,t,m,⟨i,ep⟩,⟨j,eq⟩,ta,tb,rho,f⟩ := c _ _ (cut h ab)
    (fun x e => ⟨0,by rw [h.1];exact e⟩) (fun x e => ⟨0,by rw [h.2.1];exact e⟩)
  have e := tt ep (nested h ab (Nat.le_add_right i j)).1
  have g := tl (nested h ab (Nat.le_add_left j i)).2 eq
  have w := bounds h ab (i+j)
  obtain ⟨u,v⟩ := nested h ab (Nat.zero_le (i+j))
  rw [h.1] at u
  rw [h.2.1] at v
  exact ⟨i+j,t,m,ta,tb,rho,f _ u (tr w v) e (tl w g),f _ (tr u w) v (tt e w) g⟩

theorem reach (ab : le a b) (c : Charts a b R n) (bar : Bar a b) :
    Path a b R n b := by
  let Q (x y : Value) := le a x → le x y → le y b → Path a b R n x → Path a b R n y
  apply bar Q _ _ (refl _) ab (refl _) .start
  · intro x y left right ax xy yb s
    obtain ⟨i,j⟩ := halves xy
    exact right (tr ax i) j yb (left ax i (tr j yb) s)
  · intro l r h
    obtain ⟨i,t⟩ := hit ab c h
    exact ⟨i,fun ax xy yb s => .step s (tr ax xy) yb t⟩

theorem finite (ab : le a b) (c : Charts a b R n) (bar : Bar a b) :
    GaugeBalls.Finite a b R n :=
  (GaugeCompact.criterion ab c).mp ((cost ab c).mpr (reach ab c bar))

theorem cover {G : Value → Value → Prop} (ab : le a b) (c : ∀ n, Charts a b R n)
    (bar : Bar a b)
    (stable : ∀ x y m, R x m → AdjacentSplice.Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, AdjacentSplice.Sat G x y) :
    GaugeWindow.Cover G a b R :=
  GaugeLast.balls ab (fun n => finite ab (c n) bar) stable s

#print axioms narrow
#print axioms cut
#print axioms hit
#print axioms reach
#print axioms finite
#print axioms cover
end GaugeBar
