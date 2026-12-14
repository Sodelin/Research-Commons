import ContourSquare
import BandNames
set_option autoImplicit false
namespace Strict
open QuarterArcBridge ContourSquare
open ArcTaggedGrid (insert at_even)
open ContourArcBand (cellDen)
open ContourImaginary (actual)

structure Band where
  x : Nat → Int
  s : Nat → Int
  n : Nat
  d : Int
  q : Int
  hd : 0<d
  hq : 0<q
  ends : x 0=0 ∧ x n=d
  mono : ∀ i, i<n → x i≤x (i+1)
  rc : ∀ i, i≤n → SpeedReceipt d q (x i) (s i)

def Band.D (z : Band) := z.d*z.q
def Band.L (z : Band) := lowArc z.x z.s z.n
def Band.U (z : Band) := highArc z.x z.s z.n
theorem Band.pos (z : Band) : 0<z.D := Int.mul_pos z.hd z.hq

theorem cross (z w : Band) : w.D*z.L ≤ z.D*w.U :=
  cross_independent _ _ _ _ _ _ _ _ _ _ z.hd w.hd z.hq w.hq z.ends.1 w.ends.1
    z.ends.2 w.ends.2 z.mono w.mono z.rc w.rc

abbrev Family := Int → Int → Int → Prop
def Supply (P : Family) := ∀ k : Int, 0<k → ∃ v r, P k v r
def Sound (P : Family) := ∀ k v r, 0<k → P k v r → 0<r ∧ ∃ z : Band,
  r*z.L ≤ z.D*v ∧ z.D*v ≤ r*z.U ∧ k*(z.U-z.L)<z.D

-- k = M*b; actual readings on every grid of mesh < 1/k must
-- clear a/b by at least 1/k. M may depend on the probe but not the grid.
def Lower (P : Family) (a b : Int) := ∃ M : Int, 0<M ∧
  ∀ v r, P (M*b) v r → r ≤ M*(b*v-a*r)
def Upper (P : Family) (a b : Int) := ∃ M : Int, 0<M ∧
  ∀ v r, P (M*b) v r → r ≤ M*(a*r-b*v)
def SL (a b : Int) := ∃ z : Band, a*z.D < b*z.L
def SU (a b : Int) := ∃ z : Band, b*z.U < a*z.D

theorem push {a b m v r w d c : Int} (hm : 0<m) (hb : 0<b) (hr : 0<r)
    (hd : 0<d) (cmp : d*v≤r*w) (h : c*r≤m*(b*v-a*r)) :
    c*d≤m*(b*w-a*d) := by
  have x := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
  have y := Int.mul_le_mul_of_nonneg_left cmp (Int.le_of_lt (Int.mul_pos hm hb))
  apply Int.le_of_mul_le_mul_left _ hr
  simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at x y ⊢
  omega

theorem loss {a b m d l u : Int} (thin : m*b*(u-l)<d) :
    m*(b*u-a*d) - m*(b*l-a*d) < d := by
  simp only [Int.mul_sub,Int.mul_assoc] at thin ⊢
  omega

theorem transfer {P : Family} (sup : Supply P) (snd : Sound P)
    (a b : Int) (hb : 0<b) : (Lower P a b ↔ SL a b) ∧ (Upper P a b ↔ SU a b) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨m,hm,h⟩
    obtain ⟨v,r,p⟩ := sup _ (Int.mul_pos hm hb)
    obtain ⟨hr,z,_,u,t⟩ := snd _ _ _ (Int.mul_pos hm hb) p
    have f := push (c:=1) hm hb hr z.pos u (by rw [Int.one_mul]; exact h v r p : 1*r≤m*(b*v-a*r))
    have g := loss (a:=a) t
    refine ⟨z,?_⟩
    apply Int.lt_of_not_ge
    intro n
    have x := Int.mul_le_mul_of_nonneg_left (show b*z.L-a*z.D≤0 by omega) (Int.le_of_lt hm)
    rw [Int.mul_zero] at x
    omega
  · rintro ⟨y,hy⟩
    have hm := Int.mul_pos (show (0:Int)<2 by decide) y.pos
    refine ⟨_,hm,?_⟩
    intro v r p
    obtain ⟨hr,z,l,_,t⟩ := snd _ _ _ (Int.mul_pos hm hb) p
    have j := Int.mul_le_mul_of_nonneg_left (show 1≤b*y.L-a*y.D by omega) (Int.le_of_lt hm)
    rw [Int.mul_one] at j
    have f := push (c:=2) (a:=a) hm hb y.pos z.pos (cross y z) j
    have g := loss (a:=a) t
    have w := push (c:=1) (a:=a) hm hb z.pos hr l (by omega)
    rwa [Int.one_mul] at w
  · rintro ⟨m,hm,h⟩
    obtain ⟨v,r,p⟩ := sup _ (Int.mul_pos hm hb)
    obtain ⟨hr,z,l,_,t⟩ := snd _ _ _ (Int.mul_pos hm hb) p
    have f := push (c:=1) (a:=-a) (v:=-v) (w:=-z.L) hm hb hr z.pos
      (by rw [Int.mul_neg,Int.mul_neg];omega)
      (by rw [Int.one_mul,Int.mul_neg,Int.neg_mul]; rw [show -(b*v)- -(a*r)=a*r-b*v by omega];exact h v r p)
    have g := loss (a:= -a) (u:= -z.L) (l:= -z.U) (m:=m) (b:=b) (d:=z.D)
      (by rw [show -z.L - -z.U=z.U-z.L by omega];exact t)
    refine ⟨z,?_⟩
    apply Int.lt_of_not_ge
    intro n
    have x := Int.mul_le_mul_of_nonneg_left (show b*(-z.U)- -a*z.D≤0 by rw [Int.mul_neg,Int.neg_mul];omega) (Int.le_of_lt hm)
    rw [Int.mul_zero] at x
    omega
  · rintro ⟨y,hy⟩
    have hm := Int.mul_pos (show (0:Int)<2 by decide) y.pos
    refine ⟨_,hm,?_⟩
    intro v r p
    obtain ⟨hr,z,_,u,t⟩ := snd _ _ _ (Int.mul_pos hm hb) p
    have j := Int.mul_le_mul_of_nonneg_left (show 1≤b*(-y.U)- -a*y.D by rw [Int.mul_neg,Int.neg_mul];omega) (Int.le_of_lt hm)
    rw [Int.mul_one] at j
    have f := push (c:=2) (a:=-a) (v:=-y.U) (w:=-z.L) hm hb y.pos z.pos
      (by rw [Int.mul_neg,Int.mul_neg];have := cross z y;omega) j
    have g := loss (a:= -a) (u:= -z.L) (l:= -z.U) (m:=2*y.D) (b:=b) (d:=z.D)
      (by rw [show -z.L - -z.U=z.U-z.L by omega];exact t)
    have w := push (c:=1) (a:=-a) (v:=-z.U) (w:=-v) hm hb z.pos hr
      (by rw [Int.mul_neg,Int.mul_neg];omega) (by omega)
    rw [Int.one_mul,Int.mul_neg,Int.neg_mul,show -(b*v)- -(a*r)=a*r-b*v by omega] at w
    exact w

structure Grid (k : Int) where
  x : Nat → Int
  n : Nat
  d : Int
  H : Int
  hd : 0<d
  ends : x 0=0 ∧ x n=d
  steps : ∀ i, i<n → 0≤x i ∧ x i≤x (i+1) ∧ x (i+1)-x i≤H
  fine : k*H<d

def uniform (k : Int) (hk : 0<k) : Grid k :=
  by
    have h := Int.lt_add_of_pos_right k (show (0:Int)<1 by decide)
    have d := Int.lt_trans hk h
    refine ⟨fun i => i,(k+1).toNat,k+1,1,d,⟨rfl,Int.toNat_of_nonneg (Int.le_of_lt d)⟩,?_,?_⟩
    · intro i _
      simp only [Int.natCast_add,Int.natCast_one]
      exact ⟨Int.ofNat_nonneg i,Int.le_of_lt (Int.lt_add_of_pos_right _ (show (0:Int)<1 by decide)),
        by rw [Int.add_comm,Int.add_sub_cancel]; exact Int.le_refl _⟩
    · rw [Int.mul_one]; exact h

def Arc (k v r : Int) := 0<r ∧ ∃ (g : Grid k) (t f : Nat → Int),
  (∀ i, i<g.n → g.x i≤t i ∧ t i≤g.x (i+1)) ∧
  (∀ i, i<g.n → cellDen g.d (g.x i) (t i) (g.x (i+1))*f i =
    actual g.d (g.x i) (t i) (g.x (i+1))*r) ∧ v=total f g.n

def Sq (k v r : Int) := ∃ (g : Grid k) (W : Int) (f : Nat → Int), 0<W ∧
  (∀ i, i<g.n → Pair g.d W (g.x i) (g.x (i+1)) (f i)) ∧
  r=2*g.d*W ∧ v=total f g.n

theorem arc_exists {k : Int} (g : Grid k) (t : Nat → Int)
    (tags : ∀ i, i<g.n → g.x i≤t i ∧ t i≤g.x (i+1)) : ∃ v r, Arc k v r := by
  obtain ⟨r,hr,f,h⟩ := ContourArcBand.sum_receipts_exist g.d g.x t (fun i => g.x (i+1)) g.n g.hd
  exact ⟨_,r,hr,g,t,f,tags,h,rfl⟩

theorem arc_sup : Supply Arc := by
  intro k hk
  let g := uniform k hk
  exact arc_exists g g.x (fun i hi => ⟨Int.le_refl _,(g.steps i hi).2.1⟩)

theorem sq_exists {k : Int} (g : Grid k) : ∃ v r, Sq k v r := by
  obtain ⟨w,hw,_,s,_,rs⟩ := stock (twice g.x) (center g.x) g.n _ (Int.mul_pos (by decide : (0:Int)<2) g.hd)
  exact ⟨_,_,g,w,read g.x s,hw,fun i hi => pair _ _ _ _ _ g.hd (rs i hi),rfl,rfl⟩

theorem sq_sup : Supply Sq := fun k hk => sq_exists (uniform k hk)

def inter (x t s u : Nat → Int) (n : Nat) (d q : Int) (hd : 0<d) (hq : 0<q)
    (ends : x 0=0 ∧ x n=d)
    (o : ∀ i, i<n → x i≤t i ∧ t i≤x (i+1))
    (rs : ∀ i, i≤n → SpeedReceipt d q (x i) (s i))
    (ru : ∀ i, i<n → SpeedReceipt d q (t i) (u i)) : Band :=
  ⟨insert x t,insert s u,2*n,d,q,hd,hq,⟨(at_even x t 0).trans ends.1,
    (at_even x t n).trans ends.2⟩,ArcTaggedGrid.every_step x t n o,
    ArcTaggedGrid.every_receipt x t s u d q n rs ru⟩

theorem arc_sound : Sound Arc := by
  rintro k v r hk ⟨hr,g,t,f,tags,cert,rfl⟩
  obtain ⟨q,hq,s,u,rs,ru⟩ := stock g.x t g.n g.d g.hd
  have cells (i : Nat) (hi : i<g.n) := And.intro (g.steps i hi).1
    (And.intro (tags i hi).1 (And.intro (tags i hi).2 (g.steps i hi).2.2))
  -- Compare the actual arbitrary stock with a constructed stock.
  obtain ⟨R,hR,F,c,b⟩ := ContourArcBand.whole_band g.x t s u g.n g.d q g.H g.hd
    (Int.le_of_lt hq) g.ends cells rs ru
  have eq : R*total f g.n = r*total F g.n := by
    rw [←total_scale,←total_scale]
    apply ArcTaggedGrid.total_congr
    intro i hi
    have p := Int.mul_pos (Int.mul_pos (ContourArcBand.den_pos g.d (g.x i) g.hd)
      (ContourArcBand.den_pos g.d (t i) g.hd)) (ContourArcBand.den_pos g.d (g.x (i+1)) g.hd)
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
    change cellDen g.d (g.x i) (t i) (g.x (i+1)) * _ = cellDen g.d (g.x i) (t i) (g.x (i+1)) * _
    rw [Int.mul_left_comm,cert i hi,Int.mul_left_comm _ r,c i hi]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  dsimp only at b
  rw [←ArcTaggedGrid.split_low,←ArcTaggedGrid.split_high] at b
  let z := inter g.x t s u g.n g.d q g.hd hq g.ends tags rs ru
  have l : R*z.L≤z.D*total F g.n := b.1
  have u' : z.D*total F g.n≤R*z.U := b.2.1
  have w : z.U-z.L≤g.H*q := b.2.2
  refine ⟨hr,z,?_,?_,?_⟩
  · apply Int.le_of_mul_le_mul_left _ hR
    rw [Int.mul_left_comm R r,Int.mul_left_comm R z.D,eq,Int.mul_left_comm z.D r]
    exact Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hr)
  · apply Int.le_of_mul_le_mul_left _ hR
    rw [Int.mul_left_comm R r,Int.mul_left_comm R z.D,eq,Int.mul_left_comm z.D r]
    exact Int.mul_le_mul_of_nonneg_left u' (Int.le_of_lt hr)
  · have h := Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt hk)
    rw [←Int.mul_assoc] at h
    exact Int.lt_of_le_of_lt h (Int.mul_lt_mul_of_pos_right g.fine hq)

theorem pair_eq {e W w a b v u : Int} (f : Pair e W a b v) (g : Pair e w a b u) :
    w*v=W*u := by
  dsimp only [Pair] at f g
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt f.1)
  rw [Int.mul_left_comm, f.2.2.2, Int.mul_left_comm _ W, g.2.2.2]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem sq_sound : Sound Sq := by
  rintro k v r hk ⟨g,W,f,hW,c,rfl,rfl⟩
  have hp := Int.mul_pos (show (0:Int)<2 by decide) g.hd
  obtain ⟨w,hw,s,u,rs,ru⟩ := stock (twice g.x) (center g.x) g.n _ hp
  have eq : w*total f g.n = W*total (read g.x u) g.n := by
    rw [←total_scale,←total_scale]
    apply ArcTaggedGrid.total_congr
    intro i hi
    exact pair_eq (c i hi) (pair _ _ _ _ _ g.hd (ru i hi))
  have o (i : Nat) (hi : i<g.n) : twice g.x i≤center g.x i ∧ center g.x i≤twice g.x (i+1) := by
    have := (g.steps i hi).2.1
    unfold twice center
    constructor <;> omega
  have ends : twice g.x 0=0 ∧ twice g.x g.n=2*g.d := by
    unfold twice
    rw [g.ends.1,g.ends.2,Int.mul_zero]
    exact ⟨rfl,rfl⟩
  let z := inter (twice g.x) (center g.x) s u g.n _ _ hp hw ends o rs ru
  have b := mid_band g.x s u g.n g.d w g.H g.hd g.ends g.steps rs ru
  have l : z.L≤total (read g.x u) g.n := b.1
  have h : total (read g.x u) g.n≤z.U := b.2.1
  have t : z.U-z.L≤g.H*w := b.2.2
  refine ⟨Int.mul_pos hp hW,z,?_,?_,?_⟩
  · change _≤2*g.d*w*_
    rw [Int.mul_assoc,Int.mul_assoc (2*g.d) w,eq]
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hW)) (Int.le_of_lt hp)
  · change 2*g.d*w*_≤_
    rw [Int.mul_assoc,Int.mul_assoc (2*g.d) W,eq]
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hW)) (Int.le_of_lt hp)
  · have h' := Int.mul_le_mul_of_nonneg_left t (Int.le_of_lt hk)
    rw [←Int.mul_assoc] at h'
    have d := g.hd
    have e := g.fine
    exact Int.lt_of_le_of_lt h' (Int.mul_lt_mul_of_pos_right (show k*g.H<2*g.d by omega) hw)

theorem endpoint_names (a b : Int) (hb : 0<b) :
    ((Lower Sq a b ↔ SL a b) ∧ (Upper Sq a b ↔ SU a b)) ∧
    ((Lower Arc a b ↔ SL a b) ∧ (Upper Arc a b ↔ SU a b)) :=
  ⟨transfer sq_sup sq_sound a b hb,transfer arc_sup arc_sound a b hb⟩

theorem actual_names (a b : Int) (hb : 0<b) :
    (Lower Sq a b ↔ Lower Arc a b) ∧ (Upper Sq a b ↔ Upper Arc a b) := by
  obtain ⟨⟨l,u⟩,⟨l',u'⟩⟩ := endpoint_names a b hb
  exact ⟨l.trans l'.symm,u.trans u'.symm⟩

#print axioms arc_exists
#print axioms sq_exists
#print axioms arc_sound
#print axioms sq_sound
#print axioms endpoint_names
#print axioms actual_names
end Strict
