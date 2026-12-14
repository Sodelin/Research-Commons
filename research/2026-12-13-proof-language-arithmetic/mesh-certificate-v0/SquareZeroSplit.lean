import SquarePeriod
set_option autoImplicit false

/-!
One tagged counterclockwise vertical edge at positive abscissa d.
Receipts are integer pairs over positive integer denominators as in SquarePeriod.
The tag is kept on its own subcell; only the opposite subcell is retagged.
All defects below mean original minus split. No symmetry of the grid or
midpoint convention is needed. Geometry only requires a ≤ 0 ≤ b, a ≤ t ≤ b;
in particular this includes the square side −d ≤ a ≤ b ≤ d.
-/
namespace SquareZeroSplit
open SquarePeriod

def den (d t : Int) := d*d+t*t
def tag (d a t b : Int) : Fraction := (((b-a)*t,(b-a)*d),den d t)

-- Link to the old midpoint receipt without assuming that the split tags are midpoints.
theorem midpoint (d a t b : Int) (mid : a+b=2*t) :
    let p := tag d a t b
    atEdge (d,a) (d,b) = ((4*p.1.1,4*p.1.2),4*p.2) := by
  unfold atEdge tag den
  dsimp only
  rw [mid,show d+d=2*d by omega]
  simp only [Int.sub_self,Int.zero_mul,Int.zero_add,Int.sub_zero]
  rw [show (4:Int)=2*2 by rfl]
  simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

def represents (D : Int) (p : Fraction) (v : Pt) : Prop :=
  0 < p.2 ∧ p.2*v.1=D*p.1.1 ∧ p.2*v.2=D*p.1.2

def scale (d t : Int) := d*den d t
def keep (d w t : Int) : Pt := (d*(w*t),d*(w*d))
def reset (d w t : Int) : Pt := (0,w*den d t)

theorem positive (d t : Int) (hd : 0<d) : 0<den d t :=
  Int.add_pos_of_pos_of_nonneg (Int.mul_pos hd hd) (real_nonzero_square t)

theorem keep_rep (d a t b : Int) (hd : 0<d) :
    represents (scale d t) (tag d a t b) (keep d (b-a) t) := by
  refine ⟨positive d t hd,?_,?_⟩ <;>
    simp only [tag,scale,keep,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem reset_rep (d a t b : Int) (hd : 0<d) :
    represents (scale d t) (tag d a 0 b) (reset d (b-a) t) := by
  refine ⟨positive d 0 hd,?_,?_⟩ <;>
    simp only [tag,scale,reset,den,Int.mul_zero,Int.add_zero,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

-- Sharp envelope constants for the cleared numerators.
theorem budgets (w o u : Int) (ho : 0≤o) (hu : 0≤u) (fit : o+u≤w) :
    4*(o*u)≤w*w ∧ 27*(o*(u*u))≤4*(w*(w*w)) := by
  have left := Int.mul_nonneg (show 0≤w-u-o by omega) hu
  have left2 := Int.mul_nonneg left hu
  have sq := real_nonzero_square (w-(u+u))
  have cube := Int.mul_nonneg (real_nonzero_square (w+w-(u+u+u))) (show 0≤w+(u+u+u) by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at left left2 sq cube
  constructor <;> omega

-- Given aligned numerator errors X and Y over D, clear both advertised
-- bounds: |X/D| ≤ (w/d)²/4 and −4(w/d)³/27 ≤ Y/D ≤ 0.
def bounded (d w D X Y : Int) : Prop :=
  -(D*(w*w))≤(d*d)*(4*X) ∧ (d*d)*(4*X)≤D*(w*w) ∧
  -(D*(4*(w*(w*w))))≤(d*(d*d))*(27*Y) ∧ Y≤0

theorem bounds (d w o t : Int) (hd : 0<d) (ho : 0≤o) (lo : o-t≤w) (hi : o+t≤w) :
    bounded d w (scale d t) (d*(o*t)) (-(o*(t*t))) := by
  have ht := real_nonzero_square t
  have hn := Int.le_of_lt hd
  have hw : 0≤w := by omega
  have hww := real_nonzero_square w
  have h3 := Int.mul_nonneg hn (real_nonzero_square d)
  have ds : d*(d*d)≤scale d t := by
    unfold scale den
    exact Int.mul_le_mul_of_nonneg_left (by omega) hn
  have s : -(w*w)≤4*(o*t) ∧ 4*(o*t)≤w*w ∧ 27*(o*(t*t))≤4*(w*(w*w)) := by
    by_cases h : 0≤t
    · have b := budgets w o t ho h (by omega)
      have z := Int.mul_nonneg ho h
      exact ⟨by omega,by omega,by omega⟩
    · have b := budgets w o (-t) ho (by omega) (by omega)
      have z := Int.mul_nonneg ho (show 0≤-t by omega)
      simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg] at b z
      exact ⟨by omega,by omega,by omega⟩
  have l := Int.mul_le_mul_of_nonneg_left s.1 h3
  have r := Int.mul_le_mul_of_nonneg_left s.2.1 h3
  have c := Int.mul_le_mul_of_nonneg_left s.2.2 h3
  have e := Int.mul_le_mul_of_nonneg_right ds hww
  have f := Int.mul_le_mul_of_nonneg_right ds
    (Int.mul_nonneg (show (0:Int)≤4 by decide) (Int.mul_nonneg hw hww))
  have z := Int.mul_nonneg ho ht
  unfold bounded
  simp only [Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l r c e f z ⊢
  exact ⟨by omega,by omega,by omega,by omega⟩

def low (t : Int) : Int := if t<0 then t else 0
def high (t : Int) : Int := if t<0 then 0 else t
def opposite (a t b : Int) : Int := if t<0 then b else -a

theorem split (d a t b : Int) (hd : 0<d) (ha : a≤0) (hb : 0≤b)
    (hat : a≤t) (htb : t≤b) :
    let D := scale d t
    let o := opposite a t b
    0<D ∧ a≤low t ∧ low t≤0 ∧ 0≤high t ∧ high t≤b ∧
    ∃ p q r : Pt,
      represents D (tag d a t b) p ∧
      represents D (tag d a (low t) 0) q ∧
      represents D (tag d 0 (high t) b) r ∧
      let X := p.1-q.1-r.1
      let Y := p.2-q.2-r.2
      X=d*(o*t) ∧ Y= -(o*(t*t)) ∧ bounded d (b-a) D X Y := by
  dsimp only
  refine ⟨Int.mul_pos hd (positive d t hd),?_,?_,?_,?_,?_⟩
  · unfold low; split <;> omega
  · unfold low; split <;> omega
  · unfold high; split <;> omega
  · unfold high; split <;> omega
  by_cases ht : t<0
  · simp only [low,high,opposite,if_pos ht]
    refine ⟨_,_,_,keep_rep d a t b hd,keep_rep d a t 0 hd,reset_rep d 0 t b hd,?_⟩
    dsimp only
    have X : (keep d (b-a) t).1-(keep d (0-a) t).1-(reset d (b-0) t).1=d*(b*t) := by
      simp only [keep,reset,Int.sub_mul,Int.mul_sub,Int.zero_mul,Int.mul_zero]
      omega
    have Y : (keep d (b-a) t).2-(keep d (0-a) t).2-(reset d (b-0) t).2= -(b*(t*t)) := by
      simp only [keep,reset,den,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.zero_mul,
        Int.mul_zero,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      omega
    rw [X,Y]
    exact ⟨rfl,rfl,bounds d (b-a) b t hd hb (by omega) (by omega)⟩
  · simp only [low,high,opposite,if_neg ht]
    refine ⟨_,_,_,keep_rep d a t b hd,reset_rep d a t 0 hd,keep_rep d 0 t b hd,?_⟩
    dsimp only
    have X : (keep d (b-a) t).1-(reset d (0-a) t).1-(keep d (b-0) t).1=d*(-a*t) := by
      simp only [keep,reset,Int.sub_mul,Int.mul_sub,Int.zero_mul,Int.mul_zero,Int.neg_mul,Int.mul_neg]
      omega
    have Y : (keep d (b-a) t).2-(reset d (0-a) t).2-(keep d (b-0) t).2= -(-a*(t*t)) := by
      simp only [keep,reset,den,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.zero_mul,
        Int.mul_zero,Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      omega
    rw [X,Y]
    exact ⟨rfl,rfl,bounds d (b-a) (-a) t hd (by omega) (by omega) (by omega)⟩

#print axioms midpoint
#print axioms budgets
#print axioms bounds
#print axioms split
end SquareZeroSplit
