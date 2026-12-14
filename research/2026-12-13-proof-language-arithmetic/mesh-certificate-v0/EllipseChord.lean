import Init
import Init.Omega
set_option autoImplicit false
namespace EllipseChord

def sq (x : Int) := x*x
def Z (d t : Int) := sq d + sq t
def X (a d t : Int) := a*(sq d - sq t)
def Y (b d t : Int) := 2*b*d*t
def gap (d t e u : Int) := d*u-e*t
def skew (d t e u : Int) := d*u+e*t
def along (d t e u : Int) := d*e-t*u

theorem dX (a d t e u : Int) :
    X a e u*Z d t-X a d t*Z e u = -(2*a*gap d t e u*skew d t e u) := by
  simp only [show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,X,Z,sq,gap,skew,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_neg,Int.neg_mul]
  omega

theorem dY (b d t e u : Int) :
    Y b e u*Z d t-Y b d t*Z e u = 2*b*gap d t e u*along d t e u := by
  simp only [Y,Z,sq,gap,along,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem split (d t e u : Int) :
    sq (skew d t e u)+sq (along d t e u)=Z d t*Z e u := by
  simp only [skew,along,Z,sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

-- Squared chord after clearing the coordinate denominators. The only
-- deviation from the circle based on b is the displayed anisotropy term.
theorem chord (a b d t e u : Int) :
    sq (X a e u*Z d t-X a d t*Z e u) + sq (Y b e u*Z d t-Y b d t*Z e u) =
    (4*sq (gap d t e u))*(sq b*(Z d t*Z e u)+(sq a-sq b)*sq (skew d t e u)) := by
  rw [dX,dY,←split]
  generalize gap d t e u = g
  generalize skew d t e u = x
  generalize along d t e u = y
  simp only [sq,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.add_mul,Int.mul_add,
    Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
    show (4:Int)=2*2 by rfl]
  omega

-- The secant weight evaluated when the two parameter values coincide.
-- A true circle makes its weight an exact square; for unequal axes,
-- the residual quartic differs by the single explicit quadratic term.
theorem diagonal (a b t : Int) :
    4*sq a*sq t + sq b*sq (1-sq t) =
      sq (b*(1+sq t))+4*(sq a-sq b)*sq t := by
  simp only [show (4:Int)=1+1+1+1 by rfl,sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem chart (a b d t : Int) :
    sq b*sq (X a d t)+sq a*sq (Y b d t) = sq a*sq b*sq (Z d t) := by
  simp only [show (2:Int)=1+1 by rfl,sq,X,Y,Z,Int.add_mul,Int.mul_add,
    Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

#print axioms chart
#print axioms chord
#print axioms diagonal
end EllipseChord
