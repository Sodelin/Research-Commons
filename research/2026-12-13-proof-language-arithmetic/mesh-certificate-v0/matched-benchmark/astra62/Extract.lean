import ArcCrossScale
import BandNames
set_option autoImplicit false
namespace Strict
open QuarterArcBridge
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

structure RatProbe where
  a : Int
  b : Int
  pos : 0 < b

instance : LT RatProbe := ⟨fun p q => p.a*q.b < q.a*p.b⟩

def scalar : BandNames.Family RatProbe Band :=
  ⟨fun z => ⟨z.L,z.D,z.pos⟩,fun z => ⟨z.U,z.D,z.pos⟩⟩

end Strict
namespace ComplexNames
open Strict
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

end ComplexNames
