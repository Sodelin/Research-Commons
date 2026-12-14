import EllipseChord
set_option autoImplicit false
namespace EllipseChord

-- Secant with parameter t/d to u/e: divide by Z(d,t)Z(e,u).
-- Equal endpoints are allowed (the diagonal field).
def P (d t e u : Int) := d*e*along d t e u
def Q (d t e u : Int) := d*e*skew d t e u

theorem secant (a b d t e u : Int) :
    d*e*(X a e u*Z d t-X a d t*Z e u) = gap d t e u*(-(2*a*Q d t e u)) ∧
    d*e*(Y b e u*Z d t-Y b d t*Z e u) = gap d t e u*(2*b*P d t e u) := by
  rw [dX,dY]
  constructor <;> simp only [P,Q,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

def DP (d t e u f v : Int) := P d t e u*Z f v-P e u f v*Z d t
def DQ (d t e u f v : Int) := Q d t e u*Z f v-Q e u f v*Z d t

theorem direction (d t e u f v : Int) :
    sq (DP d t e u f v)+sq (DQ d t e u f v) =
      sq (e*gap d t f v)*(Z d t*Z e u*Z f v) := by
  have p : DP d t e u f v = e*gap d t f v*(e*skew d t f v+u*along d t f v) := by
    simp only [DP,P,Z,sq,gap,skew,along,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]; omega
  have q : DQ d t e u f v = e*gap d t f v*(u*skew d t f v-e*along d t f v) := by
    simp only [DQ,Q,Z,sq,gap,skew,along,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]; omega
  rw [p,q,Int.mul_right_comm (Z d t),←split]
  generalize skew d t f v = x
  generalize along d t f v = y
  generalize e*gap d t f v = c
  simp only [Z,sq,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]; omega

theorem sq_nn (x : Int) : 0≤sq x := by
  by_cases p : 0≤x
  · exact Int.mul_nonneg p p
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem mm {a b c d : Int} (ha : 0≤a) (hc : 0≤c) (hab : a≤b) (hcd : c≤d) :
    a*c≤b*d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hab hc)
    (Int.mul_le_mul_of_nonneg_left hcd (Int.le_trans ha hab))

theorem z_lo (d t : Int) : sq d ≤ Z d t := by
  unfold Z
  have := sq_nn t
  omega

theorem z3 (d t e u f v : Int) :
    sq (d*f)*sq e ≤ Z d t*Z e u*Z f v := by
  have h := mm (Int.mul_nonneg (sq_nn d) (sq_nn e)) (sq_nn f)
    (mm (sq_nn d) (sq_nn e) (z_lo d t) (z_lo e u)) (z_lo f v)
  simpa only [sq,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h

theorem sq_prod (a b : Int) : sq (a*b)=sq a*sq b := by
  simp only [sq,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

-- Squared Euclidean difference between the two ACTUAL secant vectors,
-- cleared: <= (2M)^2 times squared outer parameter separation.
theorem variation (a b M d t e u f v : Int) (ha : sq a≤sq M) (hb : sq b≤sq M) :
    let D := Z d t*Z e u*Z f v
    sq (d*f)*(sq (2*a*DQ d t e u f v)+sq (2*b*DP d t e u f v)) ≤
      sq (2*M*gap d t f v)*sq D := by
  let D := Z d t*Z e u*Z f v
  let g := gap d t f v
  have up : sq (2*a*DQ d t e u f v)+sq (2*b*DP d t e u f v) ≤
      sq (2*M)*(sq (DP d t e u f v)+sq (DQ d t e u f v)) := by
    rw [sq_prod (2*a),sq_prod (2*b),Int.mul_add,Int.add_comm (sq (2*M)*sq (DP d t e u f v))]
    simp only [sq_prod]
    exact Int.add_le_add
      (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left ha (sq_nn 2)) (sq_nn _))
      (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hb (sq_nn 2)) (sq_nn _))
  rw [direction,sq_prod e] at up
  have l := Int.mul_le_mul_of_nonneg_left up (sq_nn (d*f))
  have z := z3 d t e u f v
  have nn : 0≤D := Int.le_trans (Int.mul_nonneg (sq_nn _) (sq_nn _)) z
  have r := Int.mul_le_mul_of_nonneg_right z (Int.mul_nonneg (sq_nn (2*M*g)) nn)
  apply Int.le_trans l
  dsimp only [g,D] at r ⊢
  simpa only [sq,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using r

#print axioms secant
#print axioms direction
#print axioms variation
end EllipseChord
