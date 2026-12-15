import ComputedHoleFixture2325
set_option autoImplicit false
set_option maxRecDepth 10000
namespace CoefficientPole.HigherPoleAudit2330
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MovingWindow (atom Near)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open CancelledHoleAudit2325 (one quotientValue)
open RationalReduction2325 (reduce residualNum residualDen)
open RationalProgram (inv)

def square : Row := ⟨[1,-2,1],1,by decide⟩
def cube : Row := ⟨[-1,3,-3,1],1,by decide⟩
def canceledNum : Row := ⟨[-1,2,0,-2,1],1,by decide⟩
def deleted := reduce canceledNum cube ⟨3,by decide⟩
def partly := reduce CancelledHoleAudit2325.oldDen cube ⟨3,by decide⟩
def offset (d : Int) (D : 0<d) (s : Int) : Value := ⟨d+s,d,D⟩

theorem square_fields (d : Int) (D : 0<d) (s : Int) :
    let x := offset d D s
    (read square x).v=d*(s*s) ∧ (read square x).d=d*d*d := by
  simp only [square, MasonGuardRational.read, MasonGuardRational.E,offset,
    List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,
    Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have A : d*(d*(s*2)) = (d*(d*s))+(d*(d*s)) := by
    rw [show (2:Int)=1+1 by decide,Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_one]
  have B : d*(d*(d*2)) = (d*(d*d))+(d*(d*d)) := by
    rw [show (2:Int)=1+1 by decide,Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_one]
  exact ⟨by omega,trivial⟩

theorem cube_fields (d : Int) (D : 0<d) (s : Int) :
    let x := offset d D s
    (read cube x).v=d*(s*s*s) ∧ (read cube x).d=d*d*d*d := by
  simp only [cube, MasonGuardRational.read, MasonGuardRational.E,offset,
    List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,
    Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have A (x : Int) : x*3=x+x+x := by omega
  simp only [A,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  exact ⟨by omega,trivial⟩

theorem one_fields (d : Int) (D : 0<d) (s : Int) :
    (read one (offset d D s)).v=d ∧ (read one (offset d D s)).d=d := by
  simp only [one, MasonGuardRational.read, MasonGuardRational.E,offset,
    List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero]
  trivial

theorem evenBoth (d : Int) (D : 0<d) (s : Int) (S : s=1 ∨ s= -1) :
    Same (quotientValue one square (offset d D s)) (atom (d*d)) := by
  have T : s*s=1 := by rcases S with rfl|rfl <;> decide
  have ⟨V,W⟩ := square_fields d D s
  rw [T,Int.mul_one] at V
  have P : 0<(read square (offset d D s)).v := by rwa [V]
  unfold quotientValue inv
  rw [dif_pos P]
  change (read one (offset d D s)).v*(read square (offset d D s)).d*1 =
    d*d*((read one (offset d D s)).d*(read square (offset d D s)).v)
  rw [V,W,(one_fields d D s).1,(one_fields d D s).2,Int.mul_one]
  ac_rfl

theorem approachBoth (k d : Int) (D : 0<d) (K : 0<k) (H : k<d) (s : Int) (S : s=1 ∨ s= -1) :
    Near k (atom 1) (offset d D s) := by
  simp only [Near,RelationalTail.Sep,atom,offset,Int.one_mul,Int.mul_one]
  rcases S with rfl|rfl <;> constructor <;> apply Int.not_le.mpr <;> omega

theorem computed_at_one :
    (read deleted.common (atom 1)).v=0 ∧
    (read (residualDen deleted) (atom 1)).v≠0 ∧
    Same (quotientValue (residualNum deleted) (residualDen deleted) (atom 1)) (atom 2) ∧
    (read partly.common (atom 1)).v=0 ∧
    (read (residualDen partly) (atom 1)).v=0 ∧
    (read (residualNum partly) (atom 1)).v≠0 := by
  refine ⟨by decide,by decide,?_,by decide,by decide,by decide⟩
  unfold Same
  decide


theorem oddBoth (d : Int) (D : 0<d) :
    Same (quotientValue one cube (offset d D 1)) (atom (d*d*d)) ∧
    Same (quotientValue one cube (offset d D (-1))) (atom (-(d*d*d))) := by
  have ⟨V,W⟩ := cube_fields d D 1
  simp only [Int.mul_one] at V
  have P : 0<(read cube (offset d D 1)).v := by rwa [V]
  have ⟨L,R⟩ := cube_fields d D (-1)
  rw [show (-1:Int)*(-1)*(-1)= -1 by decide,Int.mul_neg,Int.mul_one] at L
  have N : 0< -(read cube (offset d D (-1))).v := by rwa [L,Int.neg_neg]
  have V' : ¬0<(read cube (offset d D (-1))).v := by rw [L]; omega
  constructor
  · unfold quotientValue inv
    rw [dif_pos P]
    change (read one (offset d D 1)).v*(read cube (offset d D 1)).d*1 =
      d*d*d*((read one (offset d D 1)).d*(read cube (offset d D 1)).v)
    rw [V,W,(one_fields d D 1).1,(one_fields d D 1).2,Int.mul_one]
    ac_rfl
  · unfold quotientValue inv
    rw [dif_neg V',dif_pos N]
    change (read one (offset d D (-1))).v*(-(read cube (offset d D (-1))).d)*1 =
      -(d*d*d)*((read one (offset d D (-1))).d*(-(read cube (offset d D (-1))).v))
    rw [L,R,(one_fields d D (-1)).1,(one_fields d D (-1)).2,Int.mul_one,Int.neg_neg,Int.mul_neg,Int.neg_mul]
    congr 1
    ac_rfl

#print axioms evenBoth
#print axioms oddBoth
#print axioms approachBoth
#print axioms computed_at_one
end CoefficientPole.HigherPoleAudit2330
