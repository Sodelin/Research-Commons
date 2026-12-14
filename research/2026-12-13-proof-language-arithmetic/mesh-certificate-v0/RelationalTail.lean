import ModulusZone
import SignedOrderCore
set_option autoImplicit false
namespace RelationalTail
open ModulusZone SignedOrderCore PairArithmetic
abbrev Family := Nat → Value → Prop

-- R n x need not be functional, nested, or inhabited at every n.
def Late (R : Family) (n : Nat) (x : Value) := ∃ i, n≤i ∧ R i x
def Supply (R : Family) := ∀ n, ∃ x, Late R n x
def Sep (k : Int) (x y : Value) := x.d*y.d ≤ k*(y.v*x.d-x.v*y.d)
def Lower (R : Family) (p : Value) :=
  ∃ k : Int, 0<k ∧ ∃ n, ∀ x, Late R n x → Sep k p x
def Upper (R : Family) (p : Value) :=
  ∃ k : Int, 0<k ∧ ∃ n, ∀ x, Late R n x → Sep k x p
-- F is eventually no larger than G up to every strict tolerance.
def Below (F G : Family) := ∀ k : Int, 0<k → ∃ n, ∀ x y,
  Late F n x → Late G n y → ¬Sep k y x
def Cauchy (F : Family) := Below F F

variable {F G : Family} {n m : Nat} {p q x y : Value} {k : Int}

theorem lower_cutoff (h : n≤m) (s : Late F m x) : Late F n x := by
  obtain ⟨i,t,r⟩ := s
  exact ⟨i,Nat.le_trans h t,r⟩

private theorem triple (a b c : Int) : a*(b*c)=c*(b*a) := by
  rw [timesComm a,slide,switch b c]

private theorem cancel_plus {a b p : Int} (q : a≤p) (h : p+p≤a+b) : p≤b := by
  have r := orderJoin (negOrder q) h
  rw [←asc,comm (-p),inverse,comm 0,Int.add_zero,←asc,comm (-a),inverse,comm 0,Int.add_zero] at r
  exact r

private theorem cross_gap (x y z : Value) :
    z.d*(y.v*x.d-x.v*y.d) =
    y.d*(z.v*x.d-x.v*z.d)+x.d*(y.v*z.d-z.v*y.d) := by
  rw [timesSub,timesSub,timesSub,triple z.d y.v x.d,triple z.d x.v y.d,
      triple y.d z.v x.d]
  exact (close _ _ _).symm

private theorem scaled_mid (x y z : Value) (k : Int) :
    (x.d*y.d)*z.d+(x.d*y.d)*z.d ≤
      y.d*(2*k*(z.v*x.d-x.v*z.d))+x.d*(2*k*(y.v*z.d-z.v*y.d)) ↔ Sep k x y := by
  unfold Sep
  rw [switch y.d (2*k),switch x.d (2*k),←distribute (2*k),←cross_gap,
      slide 2 k,switch k z.d,
      timesComm (x.d*y.d) z.d]
  have u (a : Int) : (2:Int)*a=a+a := by
    change (1+1:Int)*a=a+a
    rw [distributeLeft,Int.one_mul]
  rw [←u]
  exact ⟨fun h => unscale z.pos (unscale (positive 1) h),
    fun h => scale (positive 1) (scale z.pos h)⟩

theorem split (h : Sep k x y) (z : Value) :
    Sep (2*k) x z ∨ Sep (2*k) z y := by
  by_cases a : x.d*z.d ≤ 2*k*(z.v*x.d-x.v*z.d)
  · exact .inl a
  apply Or.inr
  have u := scale y.pos (order (fun v => a (weak v)))
  rw [←slide y.d x.d, timesComm y.d x.d] at u
  have q := cancel_plus u ((scaled_mid x y z k).mpr h)
  rw [slide,timesComm y.d z.d] at q
  exact unscale x.pos q

theorem pos (hk : 0<k) (h : Sep k x y) : x.v*y.d<y.v*x.d := by
  apply (gap _ _).mpr
  exact reflectPos hk (tri (show (1:Int)≤x.d*y.d from mulPos x.pos y.pos) h)

theorem disjoint (s : Supply F) (a : Lower F p) (b : Upper F p) : False := by
  obtain ⟨k,t,n,l⟩ := a
  obtain ⟨j,w,m,u⟩ := b
  obtain ⟨v,h⟩ := s (n+m)
  have f := pos t (l v (lower_cutoff (Nat.le_add_right _ _) h))
  have g := pos w (u v (lower_cutoff (Nat.le_add_left _ _) h))
  exact noLt (weak f) g

theorem located (s : Supply F) (c : Cauchy F) (h : p.v*q.d<q.v*p.d) :
    Lower F p ∨ Upper F q := by
  let K := p.d*q.d
  have hk : 0<K := mulPos p.pos q.pos
  have e : Sep K p q := by
    have v := scale hk (show (1:Int)≤q.v*p.d-p.v*q.d from (gap _ _).mp h)
    rw [timesComm _ 1,Int.one_mul] at v
    exact v
  have big := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨n,t⟩ := c (2*(2*K)) big
  obtain ⟨z,w⟩ := s n
  rcases split e z with g|g
  · exact .inl ⟨_,big,n,fun v a =>
      (split g v).resolve_right (t z v w a)⟩
  · exact .inr ⟨_,big,n,fun v a =>
      (split g v).resolve_left (t v z a w)⟩

theorem lower_transfer (s : Supply F) (c : Below F G) (a : Lower F p) : Lower G p := by
  obtain ⟨k,t,n,h⟩ := a
  obtain ⟨m,g⟩ := c (2*k) (mulPos (positive 1) t)
  obtain ⟨v,w⟩ := s (n+m)
  exact ⟨2*k,mulPos (positive 1) t,m,fun y z =>
    (split (h v (lower_cutoff (Nat.le_add_right _ _) w)) y).resolve_right
      (g v y (lower_cutoff (Nat.le_add_left _ _) w) z)⟩

def mid (x y : Value) : Value :=
  ⟨x.v*y.d+y.v*x.d,2*(x.d*y.d),
    mulPos (positive 1) (mulPos x.pos y.pos)⟩

private theorem mid_left (r s a b : Int) :
    (a*s+b*r)*r-a*(2*(r*s)) = r*(b*r-a*s) := by
  have w : a*(2*(r*s))=r*(a*s)+r*(a*s) := by
    rw [switch a 2,switch a r]
    change (1+1:Int)*_ = _
    rw [distributeLeft,Int.one_mul]
  rw [w,timesComm _ r,distribute,timesSub,
      ←subJoin,diag,comm 0,Int.add_zero]

private theorem mid_right (r s a b : Int) :
    b*(2*(r*s))-(a*s+b*r)*s = s*(b*r-a*s) := by
  have w : b*(2*(r*s))=s*(b*r)+s*(b*r) := by
    rw [switch b 2,timesComm r s,switch b s]
    change (1+1:Int)*_ = _
    rw [distributeLeft,Int.one_mul]
  rw [w,timesComm (a*s+b*r) s,distribute,timesSub,
      ←subJoin,diag,Int.add_zero]

theorem halve (h : Sep k x y) : Sep (2*k) x (mid x y) ∧ Sep (2*k) (mid x y) y := by
  have p := scale (positive 1) h
  change 2*(x.d*y.d) ≤ 2*(k*(y.v*x.d-x.v*y.d)) at p
  rw [←slide 2 k] at p
  dsimp only [Sep,mid]
  rw [mid_left,mid_right,switch (2*k) x.d,switch (2*k) y.d,timesComm (2*(x.d*y.d)) y.d]
  exact ⟨scale x.pos p,scale y.pos p⟩

theorem compare_iff (s : Supply F) (t : Supply G) (c : Cauchy F) (d : Cauchy G) :
    Below F G ↔ (∀ p, Lower F p → Lower G p) := by
  refine ⟨fun _h _ => lower_transfer s _h,?_⟩
  intro inc k hk
  have big : 0<2*(2*k) := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨n,h⟩ := c (2*(2*k)) big
  obtain ⟨m,g⟩ := d (2*(2*k)) big
  refine ⟨n+m,?_⟩
  intro x y a b bad
  obtain ⟨l,u⟩ := halve bad
  have L : Lower F (mid y x) := ⟨2*(2*k),big,n,fun v z =>
    (split u v).resolve_right (h x v (lower_cutoff (Nat.le_add_right _ _) a) z)⟩
  have U : Upper G (mid y x) := ⟨2*(2*k),big,m,fun v z =>
    (split l v).resolve_left (g v y z (lower_cutoff (Nat.le_add_left _ _) b))⟩
  exact disjoint t (inc _ L) U

theorem same_iff (s : Supply F) (t : Supply G) (c : Cauchy F) (d : Cauchy G) :
    (Below F G ∧ Below G F) ↔ (∀ p, Lower F p ↔ Lower G p) := by
  have a := compare_iff s t c d
  have b := compare_iff t s d c
  exact ⟨fun h p => ⟨a.mp h.1 p,b.mp h.2 p⟩,
    fun h => ⟨a.mpr (fun p => (h p).mp),b.mpr (fun p => (h p).mpr)⟩⟩

#print axioms lower_cutoff
#print axioms pos
#print axioms mid
#print axioms halve
#print axioms split
#print axioms lower_transfer
#print axioms located
#print axioms disjoint
#print axioms compare_iff
#print axioms same_iff
end RelationalTail
