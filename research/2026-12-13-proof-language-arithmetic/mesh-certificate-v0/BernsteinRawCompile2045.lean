import BernsteinTimesRight2045
import RawNumeratorZero2005
set_option autoImplicit false
namespace CoefficientPole.BernsteinRawCompile
open BernsteinGeneric2035 (eval constant)
open BernsteinTimesRight (push additive)
open RawNumeratorZero (stock)

def scale : List Int → Int
  | [] => 1
  | _::cs => (Int.ofNat cs.length+1)*scale cs

def controls : List Int → Nat → Int
  | [] => fun _ => 0
  | c::cs => fun i => scale (c::cs)*c+push (controls cs) i

theorem scale_pos (cs : List Int) : 0<scale cs := by
  induction cs with
  | nil => decide
  | cons c cs H =>
    unfold scale
    apply Int.mul_pos _ H
    have J : 0 ≤ Int.ofNat cs.length := Int.ofNat_nonneg _
    omega

theorem denom (c : List Int) (v d : Int) :
    (stock v d c).2=d^c.length := by
  induction c with
  | nil => rfl
  | cons i cs I =>
    simp only [stock,I,List.length_cons,Int.pow_succ]
    exact Int.mul_comm _ _

theorem exact (cs : List Int) (u v : Int) :
    eval (controls cs) u v cs.length = scale cs*(stock v (u+v) cs).1 := by
  induction cs with
  | nil => simp [controls,scale,stock,eval]
  | cons c cs I =>
    change eval (fun i => scale (c::cs)*c+push (controls cs) i) u v (cs.length+1) =
      scale (c::cs)*(v*(stock v (u+v) cs).1+c*((u+v)*(stock v (u+v) cs).2))
    rw [additive,constant,BernsteinTimesRight.exact,I,denom,Int.pow_succ]
    simp only [scale,Int.mul_add,Int.add_mul]
    ac_rfl

#eval ((List.range 4).map (controls [3,-2,5]), scale [3,-2,5])
#print axioms scale_pos
#print axioms exact
end CoefficientPole.BernsteinRawCompile
