import Located
import ContourReal
set_option autoImplicit false
namespace ComplexNames
open Strict QuarterArcBridge SquarePeriod ContourSquare
open ContourArcBand (cellDen den_pos)
open ContourReal (actualRe)
open ContourImaginary (actual)

-- For both shapes the two coordinates are cleared on ONE positive stock.
-- The square stock need not be divisible by twice the geometric scale.
def chord (d a t b r u v : Int) : Prop :=
  cellDen d a t b*u = actualRe d a t b*r ∧
  cellDen d a t b*v = actual d a t b*r

def folded (d a b r u v : Int) : Prop :=
  let p := atEdge (d,a) (d,b)
  let q := atEdge (d,-b) (d,-a)
  0<p.2 ∧ p.2=q.2 ∧ p.2*u=r*(p.1.1+q.1.1) ∧ p.2*v=r*(p.1.2+q.1.2)

abbrev Joint := Int → Int → Int → Int → Prop
def re (P : Joint) : Family := fun k x r => ∃ y, P k x y r
def im (P : Joint) : Family := fun k y r => ∃ x, P k x y r

def tags {k : Int} (g : Grid k) (t : Nat → Int) :=
  ∀ i, i<g.n → g.x i≤t i ∧ t i≤g.x (i+1)

def arc : Joint := fun k x y r => 0<r ∧ ∃ (g : Grid k) (t u v : Nat → Int),
  tags g t ∧
  (∀ i, i<g.n → chord g.d (g.x i) (t i) (g.x (i+1)) r (u i) (v i)) ∧
  x=total u g.n ∧ y=total v g.n

def sq : Joint := fun k x y r => 0<r ∧ ∃ (g : Grid k) (u v : Nat → Int),
  (∀ i, i<g.n → folded g.d (g.x i) (g.x (i+1)) r (u i) (v i)) ∧
  x=total u g.n ∧ y=total v g.n

theorem arc_build {k : Int} (g : Grid k) (t : Nat → Int) :
    ∃ r : Int, 0<r ∧ ∃ u v : Nat → Int,
      ∀ i, i<g.n → chord g.d (g.x i) (t i) (g.x (i+1)) r (u i) (v i) := by
  let D := fun i => cellDen g.d (g.x i) (t i) (g.x (i+1))
  have pos (i : Nat) (_ : i<g.n) : 0<D i :=
    Int.mul_pos (Int.mul_pos (den_pos g.d _ g.hd) (den_pos g.d _ g.hd)) (den_pos g.d _ g.hd)
  obtain ⟨r,hr,f,c⟩ := finite_stock D g.n 1 (by decide) pos
  have pay (i : Nat) (hi : i<g.n) (a : Int) : D i*(a*f i)=a*r := by
    rw [Int.mul_left_comm,(c i hi).2,Int.one_mul]
  exact ⟨r,hr,fun i => actualRe g.d (g.x i) (t i) (g.x (i+1))*f i,
    fun i => actual g.d (g.x i) (t i) (g.x (i+1))*f i,
    fun i hi => ⟨pay i hi _,pay i hi _⟩⟩

theorem sq_build {k : Int} (g : Grid k) :
    ∃ r : Int, 0<r ∧ ∃ u v : Nat → Int,
      ∀ i, i<g.n → folded g.d (g.x i) (g.x (i+1)) r (u i) (v i) := by
  have hd := Int.mul_pos (show (0:Int)<2 by decide) g.hd
  obtain ⟨w,hw,_,s,_,rs⟩ := stock (twice g.x) (center g.x) g.n _ hd
  refine ⟨_,Int.mul_pos hd hw,fun _ => 0,read g.x s,?_⟩
  intro i hi
  have h := pair g.d w (g.x i) (g.x (i+1)) (s i) g.hd (rs i hi)
  exact ⟨h.1,h.2.1,by rw [h.2.2.1,Int.mul_zero,Int.mul_zero],h.2.2.2⟩

theorem arc_supply (k : Int) (hk : 0<k) : ∃ x y r, arc k x y r := by
  let g := uniform k hk
  obtain ⟨r,hr,u,v,c⟩ := arc_build g g.x
  exact ⟨_,_,r,hr,g,g.x,u,v,fun i hi => ⟨Int.le_refl _,(g.steps i hi).2.1⟩,c,rfl,rfl⟩

theorem sq_supply (k : Int) (hk : 0<k) : ∃ x y r, sq k x y r := by
  let g := uniform k hk
  obtain ⟨r,hr,u,v,c⟩ := sq_build g
  exact ⟨_,_,r,hr,g,u,v,c,rfl,rfl⟩

theorem mirror {d a b r u v : Int} (h : folded d a b r u v) :
    u=0 ∧ Pair d r a b (2*d*v) := by
  unfold folded at h
  unfold Pair
  rw [SquareFold.mirror_edge] at h ⊢
  simp only [Int.add_right_neg, Int.mul_zero] at h
  refine ⟨?_,h.1,rfl,Int.add_right_neg _,?_⟩
  · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt h.1)
    rw [h.2.2.1,Int.mul_zero]
  · rw [Int.mul_left_comm, h.2.2.2, Int.mul_assoc (2*d) r]

theorem sq_zero {k x y r : Int} (p : sq k x y r) : x=0 := by
  obtain ⟨_,g,u,v,c,rfl,_⟩ := p
  rw [ArcTaggedGrid.total_congr u (fun i => 0*v i) g.n (fun i hi => by
    dsimp only;rw [Int.zero_mul];exact (mirror (c i hi)).1),total_scale,Int.zero_mul]

-- Exact constant for any stock, not just the one produced by whole_real_band.
theorem real_bound {k : Int} (g : Grid k) (t u v : Nat → Int) (r : Int)
    (hr : 0<r) (h : tags g t)
    (c : ∀ i, i<g.n → chord g.d (g.x i) (t i) (g.x (i+1)) r (u i) (v i)) :
    -(2*g.H*r)≤g.d*total u g.n ∧ g.d*total u g.n≤2*g.H*r := by
  have a (i : Nat) (hi : i<g.n) := ContourReal.cell_scaled g.d _ _ _ g.H r _ g.hd hr
    (h i hi).1 (h i hi).2 (g.steps i hi).2.2 (c i hi).1
  have U := total_le _ _ g.n (fun i hi => (a i hi).2)
  have L := total_le (fun i => (-(2*g.H*r))*(g.x (i+1)-g.x i))
    (fun i => (g.d*g.d)*u i) g.n (fun i hi => by
      dsimp only;rw [Int.neg_mul]; exact (a i hi).1)
  rw [total_scale,total_scale,ContourReal.total_forward,g.ends.1,g.ends.2,Int.sub_zero] at L U
  rw [Int.mul_comm (-(2*g.H*r)) g.d,Int.mul_assoc g.d] at L
  rw [Int.mul_comm (2*g.H*r) g.d,Int.mul_assoc g.d] at U
  exact ⟨Int.le_of_mul_le_mul_left L g.hd,Int.le_of_mul_le_mul_left U g.hd⟩

theorem im_arc : Sound (im arc) := by
  rintro k y r hk ⟨_,hr,g,t,u,v,h,c,_,rfl⟩
  exact arc_sound _ _ _ hk ⟨hr,g,t,v,h,fun i hi => (c i hi).2,rfl⟩

theorem im_sq : Sound (im sq) := by
  rintro k y r hk ⟨_,hr,g,u,v,c,_,rfl⟩
  have hd := Int.mul_pos (show (0:Int)<2 by decide) g.hd
  have j : Sq k (2*g.d*total v g.n) (2*g.d*r) :=
    ⟨g,r,fun i => 2*g.d*v i,hr,fun i hi => (mirror (c i hi)).2,rfl,(total_scale _ _ _).symm⟩
  obtain ⟨_,z,l,h,w⟩ := sq_sound _ _ _ hk j
  rw [Int.mul_assoc (2*g.d) r,Int.mul_left_comm z.D (2*g.d)] at l h
  exact ⟨hr,z,Int.le_of_mul_le_mul_left l hd,Int.le_of_mul_le_mul_left h hd,w⟩

theorem real_fine {k x y r : Int} (hk : 0<k) (p : arc k x y r) :
    -(2*r)<k*x ∧ k*x<2*r := by
  obtain ⟨hr,g,t,u,v,h,c,rfl,_⟩ := p
  obtain ⟨l,w⟩ := real_bound g t u v r hr h c
  have f := Int.mul_lt_mul_of_pos_right g.fine (Int.mul_pos (show (0:Int)<2 by decide) hr)
  have L := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hk)
  have U := Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt hk)
  rw [Int.mul_neg,Int.mul_left_comm k g.d] at L
  rw [Int.mul_left_comm k g.d] at U
  rw [Int.mul_assoc,Int.mul_left_comm g.H 2,←Int.mul_assoc 2] at f
  constructor
  · apply Int.lt_of_not_ge
    intro b
    have j := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt g.hd)
    rw [Int.mul_neg] at j
    omega
  · apply Int.lt_of_not_ge
    intro b
    have j := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt g.hd)
    omega

-- Two independent precision tests; only the endpoint overlap crosses shapes.
theorem away {k m v r w s : Int} (hk : 0<k) (hm : 0<m) (hr : 0<r) (hs : 0<s)
    (z t : Band) (u : z.D*v≤r*z.U) (l : s*t.L≤t.D*w)
    (a : k*(z.U-z.L)<z.D) (b : m*(t.U-t.L)<t.D) :
    k*m*(s*v-r*w)<r*s*(k+m) := by
  have km := Int.mul_pos hk hm
  have rs := Int.mul_pos hr hs
  have U := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt (Int.mul_pos t.pos (Int.mul_pos hs km)))
  have L := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt (Int.mul_pos z.pos (Int.mul_pos hr km)))
  have A := Int.mul_lt_mul_of_pos_left a (Int.mul_pos t.pos (Int.mul_pos rs hm))
  have B := Int.mul_lt_mul_of_pos_left b (Int.mul_pos z.pos (Int.mul_pos rs hk))
  have C := Int.mul_le_mul_of_nonneg_left (cross z t) (Int.le_of_lt (Int.mul_pos rs km))
  apply Int.lt_of_not_ge
  intro h
  have H := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos z.pos t.pos))
  simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at U L A B C H
  omega

theorem joint_modulus {k m x y r u v s : Int} (hk : 0<k) (hm : 0<m)
    (p : arc k x y r) (q : sq m u v s) :
    0<r ∧ 0<s ∧ u=0 ∧
    (-(2*(r*s))<k*(s*x-r*u) ∧ k*(s*x-r*u)<2*(r*s)) ∧
    (-(r*s*(k+m))<k*m*(s*y-r*v) ∧ k*m*(s*y-r*v)<r*s*(k+m)) := by
  obtain ⟨hr,z,l,h,a⟩ := im_arc _ _ _ hk ⟨x,p⟩
  obtain ⟨hs,t,l',h',b⟩ := im_sq _ _ _ hm ⟨u,q⟩
  refine ⟨hr,hs,sq_zero q,?_,?_,away hk hm hr hs z t h l' a b⟩
  · obtain ⟨j,w⟩ := real_fine hk p
    have L := Int.mul_lt_mul_of_pos_right j hs
    have U := Int.mul_lt_mul_of_pos_right w hs
    rw [sq_zero q,Int.mul_zero,Int.sub_zero,Int.mul_comm s x,←Int.mul_assoc k,←Int.mul_assoc 2]
    rw [Int.neg_mul] at L
    exact ⟨L,U⟩
  · have hq := away hm hk hs hr t z h' l b a
    rw [Int.mul_comm m k,Int.mul_comm s r,Int.add_comm m k] at hq
    rw [Int.mul_sub] at hq ⊢
    omega

-- Real strict probes use exactly Strict.Lower and Strict.Upper, not mere
-- eventual strict inequalities. In particular a zero probe fails on both sides.
def Vanish (P : Family) : Prop :=
  (∀ k : Int, 0<k → ∀ x r, P k x r → 0<r ∧ -(2*r)<k*x ∧ k*x<2*r) ∧
  (∀ k : Int, 0<k → ∃ x r, P k x r ∧ -r<k*x ∧ k*x<r)

theorem zero_names {P : Family} (h : Vanish P) (a b : Int) (hb : 0<b) :
    (Lower P a b ↔ a<0) ∧ (Upper P a b ↔ 0<a) := by
  have hp := Int.mul_pos (show (0:Int)<3 by decide) hb
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨m,hm,c⟩
    have hk := Int.mul_pos hm hb
    obtain ⟨x,r,p,_,u⟩ := h.2 _ hk
    have j := c x r p
    rw [Int.mul_sub,←Int.mul_assoc m b] at j
    apply Int.lt_of_not_ge
    intro n
    have := Int.mul_nonneg (Int.le_of_lt hm) (Int.mul_nonneg n (Int.le_of_lt (h.1 _ hk _ _ p).1))
    omega
  · intro n
    refine ⟨3,by decide,?_⟩
    intro x r p
    obtain ⟨hr,l,_⟩ := h.1 _ hp _ _ p
    have j := Int.mul_le_mul_of_nonneg_right (show a≤-1 by omega) (Int.le_of_lt hr)
    rw [Int.neg_mul,Int.one_mul] at j
    rw [Int.mul_sub,←Int.mul_assoc 3 b]
    omega
  · rintro ⟨m,hm,c⟩
    have hk := Int.mul_pos hm hb
    obtain ⟨x,r,p,l,_⟩ := h.2 _ hk
    have j := c x r p
    rw [Int.mul_sub,←Int.mul_assoc m b] at j
    apply Int.lt_of_not_ge
    intro n
    have t := Int.mul_le_mul_of_nonneg_right n (Int.le_of_lt (h.1 _ hk _ _ p).1)
    rw [Int.zero_mul] at t
    have f := Int.mul_le_mul_of_nonneg_left t (Int.le_of_lt hm)
    rw [Int.mul_zero] at f
    omega
  · intro n
    refine ⟨3,by decide,?_⟩
    intro x r p
    obtain ⟨hr,_,u⟩ := h.1 _ hp _ _ p
    have j := Int.mul_le_mul_of_nonneg_right (show 1≤a by omega) (Int.le_of_lt hr)
    rw [Int.one_mul] at j
    rw [Int.mul_sub,←Int.mul_assoc 3 b]
    omega

theorem arc_zero_name : Vanish (re arc) := by
  constructor
  · rintro k hk x r ⟨_,p⟩
    exact ⟨p.1,real_fine hk p⟩
  · intro k hk
    obtain ⟨x,y,r,p⟩ := arc_supply _ (Int.mul_pos (show (0:Int)<2 by decide) hk)
    have s := real_fine (Int.mul_pos (show (0:Int)<2 by decide) hk) p
    rw [Int.mul_assoc 2 k] at s
    refine ⟨x,r,⟨y,?_⟩,by omega,by omega⟩
    obtain ⟨hr,g,t,u,v,tt,c,w,z⟩ := p
    have j := g.fine
    rw [Int.mul_assoc] at j
    have d := g.hd
    let f : Grid k := ⟨g.x,g.n,g.d,g.H,g.hd,g.ends,g.steps,by omega⟩
    exact ⟨hr,f,t,u,v,tt,c,w,z⟩

theorem sq_zero_name : Vanish (re sq) := by
  constructor
  · rintro k _ x r ⟨_,p⟩
    have hr := p.1
    rw [sq_zero p,Int.mul_zero]
    exact ⟨hr,by omega,by omega⟩
  · intro k hk
    obtain ⟨x,y,r,p⟩ := sq_supply k hk
    refine ⟨x,r,⟨y,p⟩,?_⟩
    have hr := p.1
    rw [sq_zero p,Int.mul_zero]
    constructor <;> omega

def Names (P : Joint) (p : RatProbe) :=
  ((Lower (re P) p.a p.b ↔ p.a<0) ∧ (Upper (re P) p.a p.b ↔ 0<p.a)) ∧
  ((Lower (im P) p.a p.b ↔ BandNames.Lower scalar p) ∧
   (Upper (im P) p.a p.b ↔ BandNames.Upper scalar p))

theorem complex_names (p : RatProbe) : Names arc p ∧ Names sq p := by
  have from_joint (P : Joint) (sup : ∀ k : Int, 0<k → ∃ x y r, P k x y r)
      (v : Vanish (re P)) (s : Sound (im P)) : Names P p := by
    have supply : Supply (im P) := by
      intro k hk
      obtain ⟨x,y,r,h⟩ := sup k hk
      exact ⟨y,r,x,h⟩
    obtain ⟨l,u⟩ := transfer supply s p.a p.b p.pos
    obtain ⟨j,w⟩ := (endpoint_names p.a p.b p.pos).2
    obtain ⟨a,b⟩ := (anchors p).2
    exact ⟨zero_names v _ _ p.pos,(l.trans j.symm).trans a,(u.trans w.symm).trans b⟩
  exact ⟨from_joint arc arc_supply arc_zero_name im_arc,from_joint sq sq_supply sq_zero_name im_sq⟩

#print axioms arc_build
#print axioms sq_build
#print axioms real_bound
#print axioms joint_modulus
#print axioms arc_zero_name
#print axioms sq_zero_name
#print axioms complex_names
end ComplexNames
