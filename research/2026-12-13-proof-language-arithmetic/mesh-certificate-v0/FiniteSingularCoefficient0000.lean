import HigherPoleAudit2330
import ReductionOrderFixture2350
set_option autoImplicit false
namespace CoefficientPole.FiniteSingularCoefficient0000
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open AdjacentSplice (Same)
open HigherPoleAudit2330 (cube square offset)
open CancelledHoleAudit2325 (quotientValue)
open RationalProgram (inv)
open NamedGraph (constant)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)

def xrow : Row := ⟨[0,1],1,by decide⟩

theorem x_fields (d : Int) (D : 0<d) (s : Int) :
    (read xrow (offset d D s)).v=(d+s)*d ∧ (read xrow (offset d D s)).d=d*d := by
  simp only [xrow,MasonGuardRational.read,MasonGuardRational.E,offset,
    List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero]
  trivial

theorem bothExact (d : Int) (D : 0<d) :
    Same (quotientValue xrow cube (offset d D 1)) (atom (d*d*d+d*d)) ∧
    Same (quotientValue xrow cube (offset d D (-1))) (atom (-(d*d*d)+d*d)) := by
  have ⟨V,W⟩ := HigherPoleAudit2330.cube_fields d D 1
  simp only [Int.mul_one] at V
  have P : 0<(read cube (offset d D 1)).v := by rwa [V]
  have ⟨L,R⟩ := HigherPoleAudit2330.cube_fields d D (-1)
  rw [show (-1:Int)*(-1)*(-1)= -1 by decide,Int.mul_neg,Int.mul_one] at L
  have N : 0< -(read cube (offset d D (-1))).v := by rwa [L,Int.neg_neg]
  have V' : ¬0<(read cube (offset d D (-1))).v := by rw [L]; omega
  constructor
  · unfold quotientValue inv
    rw [dif_pos P]
    change (read xrow (offset d D 1)).v*(read cube (offset d D 1)).d*1 =
      (d*d*d+d*d)*((read xrow (offset d D 1)).d*(read cube (offset d D 1)).v)
    rw [V,W,(x_fields d D 1).1,(x_fields d D 1).2,Int.mul_one]
    simp only [Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_assoc]
  · unfold quotientValue inv
    rw [dif_neg V',dif_pos N]
    change (read xrow (offset d D (-1))).v*(-(read cube (offset d D (-1))).d)*1 =
      (-(d*d*d)+d*d)*((read xrow (offset d D (-1))).d*(-(read cube (offset d D (-1))).v))
    rw [L,R,(x_fields d D (-1)).1,(x_fields d D (-1)).2,Int.mul_one,Int.neg_neg]
    simp only [Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_assoc]
    rw [Int.neg_add,Int.one_mul,Int.neg_neg]

theorem sameOrder (n : Nat) :
    OrderAt cube (atom 0) (atom 2) (constant (atom 1)) n ↔ n=3 := by
  have H := ReductionOrderFixture2350.originalOrderThree
  exact ⟨fun T => IntrinsicRootOrder2320.unique T H,fun E => E.symm ▸ H⟩

theorem sameLeadingDifferentEven (d : Int) (D : 0<d) :
    (-(d*d*d)+d*d)+(d*d*d+d*d)=2*(d*d) ∧
    (-(d*d*d))+(d*d*d)=0 ∧ 0<2*(d*d) := by
  refine ⟨?_,by omega,Int.mul_pos (by decide) (Int.mul_pos D D)⟩
  omega


/-- Formal coefficient pairs r+s·α, using only α²=2. They do not
select or construct a completed real number. -/
abbrev Pair := Int × Int
def add (x y : Pair) : Pair := (x.1+y.1,x.2+y.2)
def mul (x y : Pair) : Pair := (x.1*y.1+2*x.2*y.2,x.1*y.2+x.2*y.1)

def sum (f g : List Pair) : List Pair :=
  match f,g with
  | [],g => g
  | f,[] => f
  | x::xs,y::ys => add x y :: sum xs ys

def product (f g : List Pair) : List Pair :=
  match f with
  | [] => []
  | x::xs => sum (g.map (mul x)) ((0,0)::product xs g)

def squareShift : List Pair := [(8,0),(0,4),(1,0)]

#eval product [(0,2),(1,0)] [(0,2),(1,0)]
#eval sum [(16,0)] (product [(-2,0),(0,1)] squareShift)
#eval product [(2,0),(0,-1)] squareShift
theorem squareShiftExact :
    product [(0,2),(1,0)] [(0,2),(1,0)] = [(8,0),(0,4),(1,0)] := rfl

theorem clearedRemainder :
    sum [(16,0)] (product [(-2,0),(0,1)] squareShift) =
      [(0,0),(0,0),(6,0),(0,1)] := rfl

/-- A scaled first-order inverse certificate for 8+4αh+h².
    The first two coefficients of the inverse are 2/16 and -α/16.
    The equality is checked before evaluating at any root name. -/
theorem inverseTwoTerms :
    product [(2,0),(0,-1)] squareShift =
      [(16,0),(0,0),(-6,0),(0,-1)] := rfl

#print axioms bothExact
#print axioms sameOrder
#print axioms sameLeadingDifferentEven
#print axioms squareShiftExact
#print axioms clearedRemainder
#print axioms inverseTwoTerms
end CoefficientPole.FiniteSingularCoefficient0000
