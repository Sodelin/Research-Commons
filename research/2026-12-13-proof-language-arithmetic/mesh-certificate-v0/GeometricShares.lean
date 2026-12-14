import Init
import Init.Omega
set_option autoImplicit false

namespace GeometricShares
abbrev P := Int × Int
def sc (n : Int) (p : P) : P := (n*p.1,n*p.2)
def add (a b : P) : P := (a.1+b.1,a.2+b.2)
def diff (a b : P) : P := (a.1-b.1,a.2-b.2)
def det (a b : P) : Int := a.1*b.2-a.2*b.1
def area2 (a b c : P) : Int := det (diff b a) (diff c a)
def sqNorm (a : P) : Int := a.1*a.1+a.2*a.2

theorem det_self (a : P) : det a a=0 := by
  simp [det,Int.mul_comm]

theorem det_sc_l (n : Int) (a b : P) : det (sc n a) b=n*det a b := by
  simp only [det,sc,Int.mul_sub,Int.mul_assoc]
theorem det_sc_r (n : Int) (a b : P) : det a (sc n b)=n*det a b := by
  simp only [det,sc,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm]

theorem det_add_l (a b c : P) : det (add a b) c=det a c+det b c := by
  simp only [det,add,Int.add_mul]
  omega
theorem det_add_r (a b c : P) : det a (add b c)=det a b+det a c := by
  simp only [det,add,Int.mul_add]
  omega

theorem area_split (a b c x : P) :
    area2 a b c=area2 x b c+area2 a x c+area2 a b x := by
  simp only [area2,det,diff,Int.mul_sub,Int.sub_mul,Int.mul_comm]
  omega

-- Store only two relative contributions at the port based at a.
-- The third area weight is what remains of the common whole.
theorem shares (a b c x : P) (q r s : Int)
    (link : sc q (diff x a)=add (sc r (diff b a)) (sc s (diff c a))) :
    q*area2 a x c=r*area2 a b c ∧
    q*area2 a b x=s*area2 a b c ∧
    q*area2 x b c=(q-r-s)*area2 a b c := by
  have r' : q*area2 a x c=r*area2 a b c := by
    unfold area2
    rw [←det_sc_l,link,det_add_l,det_sc_l,det_sc_l,det_self,Int.mul_zero,Int.add_zero]
  have s' : q*area2 a b x=s*area2 a b c := by
    unfold area2
    rw [←det_sc_r,link,det_add_r,det_sc_r,det_sc_r,det_self,Int.mul_zero,Int.zero_add]
  refine ⟨r',s',?_⟩
  have all := congrArg (fun z => q*z) (area_split a b c x)
  simp only [Int.mul_add] at all
  simp only [Int.sub_mul]
  omega

-- The case suggested by a point on a chosen side: no hypotenuse,
-- right-angle witness, absolute value, or trigonometric function needed.
theorem common_apex (a b c x : P) (q r : Int)
    (edge : sc q (diff x a)=sc r (diff b a)) :
    q*area2 a x c=r*area2 a b c ∧
    q*area2 x b c=(q-r)*area2 a b c := by
  have full : sc q (diff x a)=add (sc r (diff b a)) (sc 0 (diff c a)) := by
    rw [edge]
    simp [add,sc]
  have h := shares a b c x q r 0 full
  exact ⟨h.1, by simpa using h.2.2⟩

def circleDen (d t : Int) : Int := d*d+t*t
def circleNum (d t : Int) : P := (d*d-t*t,(d+d)*t)

theorem circle_unit (d t : Int) : sqNorm (circleNum d t) = circleDen d t*circleDen d t := by
  simp only [sqNorm,circleNum,circleDen,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

theorem norm_scaled (d : Int) (a : P) : sqNorm (sc d a)=(d*d)*sqNorm a := by
  simp only [sqNorm,sc,Int.mul_add,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

-- Literal numerator of the chord, after passing the two positive
-- circle-scale receipts into one common rational representation.
theorem circle_chord_vector (d s t : Int) :
    diff (sc (circleDen d t) (circleNum d s)) (sc (circleDen d s) (circleNum d t)) =
      sc ((d+d)*(s-t)) (-(d*(s+t)),d*d-s*t) := by
  apply Prod.ext <;>
    simp only [diff,sc,circleDen,circleNum,Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,
      Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] <;> omega

theorem circle_chord_sq (d s t : Int) :
    sqNorm (diff (sc (circleDen d t) (circleNum d s)) (sc (circleDen d s) (circleNum d t))) =
      (((d+d)*(s-t))*((d+d)*(s-t)))*(circleDen d s*circleDen d t) := by
  rw [circle_chord_vector,norm_scaled]
  have e : sqNorm (-(d*(s+t)),d*d-s*t)=circleDen d s*circleDen d t := by
    simp only [sqNorm,circleDen,Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,
      Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  rw [e]

-- Left/right endpoint weights bound the squared length of every chord
-- with parameters s/d to t/d on a single quadrant. The comparison
-- stays in cleared coordinates instead of putting square roots in the checker.
theorem chord_endpoint_bounds (d s t : Int) (hd : 0<d) (hs : 0≤s) (hst : s≤t) :
    let k := (d+d)*(t-s)
    let a := circleDen d s
    let b := circleDen d t
    let L := sqNorm (diff (sc b (circleNum d s)) (sc a (circleNum d t)))
    0<a ∧ a≤b ∧ (k*k)*(a*a)≤L ∧ L≤(k*k)*(b*b) := by
  dsimp only
  let a := circleDen d s
  let b := circleDen d t
  let k := (d+d)*(t-s)
  have L : sqNorm (diff (sc b (circleNum d s)) (sc a (circleNum d t))) =
    (k*k)*(a*b) := by
    rw [circle_chord_sq]
    unfold k a b
    simp only [Int.sub_eq_add_neg,Int.mul_add,Int.mul_neg,Int.neg_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc]
    omega
  have ha : 0<a := by
    unfold a circleDen
    have d' := Int.mul_pos hd hd
    have s' := Int.mul_nonneg hs hs
    omega
  have e : a≤b := by
    unfold a b circleDen
    have t' : 0≤t := by omega
    have ab := Int.le_trans (Int.mul_le_mul_of_nonneg_right hst hs)
      (Int.mul_le_mul_of_nonneg_left hst t')
    omega
  have kn : 0≤k := Int.mul_nonneg (by omega) (by omega)
  have kk := Int.mul_nonneg kn kn
  have a' := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt ha)) kk
  have b' := Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_right e (Int.le_trans (Int.le_of_lt ha) e)) kk
  change 0<a ∧ a≤b ∧ (k*k)*(a*a)≤_ ∧ _≤(k*k)*(b*b)
  rw [L]
  exact ⟨ha,e,a',b'⟩

def rotateAction (a b : P) : P := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

-- Compose two rational circle directions directly in their projective
-- input ports. No angle, trig operation, or divided endpoint required.
theorem direction_composition (d s e t : Int) :
    rotateAction (circleNum d s) (circleNum e t) =
      circleNum (d*e-s*t) (s*e+d*t) ∧
    circleDen d s * circleDen e t = circleDen (d*e-s*t) (s*e+d*t) := by
  constructor
  · apply Prod.ext <;>
      simp only [rotateAction,circleNum,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
        Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] <;> omega
  · simp only [circleDen,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc]
    omega

#print axioms direction_composition
#print axioms chord_endpoint_bounds
#print axioms shares
#print axioms common_apex
#print axioms circle_unit
#print axioms circle_chord_sq
end GeometricShares

/-!
# Shapes first: area shares, circle directions and chords

This file contains three exact interfaces for the same derivation family.
They do not require a clock, a recursively generated mesh, division,
square roots, angle measure, or any trigonometric function.

* Store one triangle, a point, and a shared displacement ratio. The
  signed double-area receipts read its three component weights directly.
  On one side, the two subtriangles have the proportions of the two
  side pieces: see common_apex. A hypotenuse is allowed but is not a
  requirement. The statement is oriented, so a degenerate base has an
  exact equality but cannot be used as a denominator to recover a unique
  area ratio. Equal base lengths with different heights are insufficient.
* The rational direction chart is represented by an integer numerator
  pair and a denominator. circle_unit checks its norm without any angle.
  direction_composition checks how the two projective parameter pairs
  compose, including the chart point with zero first parameter (provided
  the pair itself is nonzero). This is the rational angle-addition
  arithmetic before an angle measure or ordinary sine and cosine are
  introduced. Ordinary signed integer arithmetic remains in this
  interpretation layer.
* To expose the size of an edge on the circle, circle_chord_sq and
  chord_endpoint_bounds give the exact chord and enclose it by the two
  endpoint weights, entirely with cleared squared distances. The
  positive-denominator guard is supplied in chord_endpoint_bounds. In
  ordinary geometry the positive chord is then between twice the
  parameter width divided by the upper and lower endpoint factors,
  respectively. Summing these brackets over an arbitrary rational
  quadrant grid and taking cofinal agreement is the proposed link to the
  square period. That final arc-length/contour equality and numerical
  interpretation of trigonometric functions are not yet kernel-checked.

The declarations below the import use explicit integer arithmetic, not
numbers from no assumptions. The earlier relational checker can store
the witnesses without assuming these weights, but it cannot identify
numerical ratios from unrelated labels alone.
-/
