import Init
import Init.Omega
set_option autoImplicit false
namespace FifthTurn
def sq (x : Int) := x*x
def fifth (x : Int) := x*x*x*x*x
def trace5 (d s : Int) :=
  fifth s - 5*d*d*s*s*s + 5*d*d*d*d*s

-- Cleared trace identity for the fifth power of a unit-circle point.
-- Here s is twice its real-coordinate numerator and d its scale.
theorem trace_of_circle (x y d : Int) (h : sq x+sq y=sq d) :
    trace5 d (2*x) = 2*(fifth x-10*x*x*x*y*y+5*x*y*y*y*y) := by
  have h' : d*d=x*x+y*y := h.symm
  have hs : d*d*d*d=(x*x+y*y)*(x*x+y*y) := by
    rw [show d*d*d*d=(d*d)*(d*d) by ac_rfl,h']
  unfold trace5 fifth
  rw [show (5:Int)*d*d*(2*x)*(2*x)*(2*x) =5*(d*d)*(2*x)*(2*x)*(2*x) by ac_rfl,
    show (5:Int)*d*d*d*d*(2*x)=5*(d*d*d*d)*(2*x) by ac_rfl,hs,h']
  simp only [show (2:Int)=1+1 by rfl,show (5:Int)=1+1+1+1+1 by rfl,
    show (10:Int)=5+5 by rfl,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem factor (d s : Int) :
    trace5 d s - 2*fifth d = (s-2*d)*sq (sq s+d*s-sq d) := by
  simp only [trace5,fifth,sq,show (2:Int)=1+1 by rfl,show (5:Int)=1+1+1+1+1 by rfl,
    Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega
theorem golden (d s : Int) (nonidentity : s≠2*d)
    (closes : trace5 d s=2*fifth d) :
    sq (s+d)-d*(s+d)=sq d := by
  have e := factor d s
  rw [closes,Int.sub_self] at e
  have q := (Int.mul_eq_zero.mp e.symm).resolve_left (by omega)
  have w := (Int.mul_eq_zero.mp q).elim id id
  unfold sq at w ⊢
  simp only [Int.add_mul,Int.mul_add,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega
#print axioms trace_of_circle
#print axioms golden
end FifthTurn
