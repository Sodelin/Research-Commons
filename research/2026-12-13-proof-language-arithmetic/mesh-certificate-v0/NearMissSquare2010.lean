import RawNumeratorZero2005
import BernsteinMidpoint2005
set_option autoImplicit false
namespace CoefficientPole.NearMissSquare
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read E)
open ModulusZone (Value)

def q : Row := ⟨[262145,-1048576,1048576],1048576,by decide⟩

theorem homogeneous (v d : Int) :
    262145*d*d - 1048576*v*d + 1048576*v*v =
      262144*(2*v-d)*(2*v-d) + d*d := by
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc]
  have A : 262144 * (2 * (v * (2 * v))) = 1048576*(v*v) := by
    calc
      _ = (262144*2*2)*(v*v) := by ac_rfl
      _ = _ := rfl
  have B : 262144 * (d * (2 * v)) = 524288*(v*d) := by
    calc
      _ = (262144*2)*(v*d) := by ac_rfl
      _ = _ := rfl
  have C : 262144*(2*(v*d))=524288*(v*d) := by
    rw [←Int.mul_assoc]
    rfl
  rw [A,B,C]
  omega

theorem stock_exact (x : Value) :
    (E x q.num).v = x.d*(262144*(2*x.v-x.d)*(2*x.v-x.d)+x.d*x.d) := by
  rw [←show (RawNumeratorZero.stock x.v x.d q.num).1 = (E x q.num).v by
    exact congrArg Prod.fst (RawNumeratorZero.exact x q.num)]
  rw [←homogeneous]
  simp [q,RawNumeratorZero.stock,Int.mul_add,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  rw [show x.v * (x.d * (x.d * -1048576)) =
      -(x.v * (x.d * (x.d * 1048576))) by
    rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]]
  omega

theorem read_lower (x : Value) : (read q x).d ≤ 1048576*(read q x).v := by
  change 1048576*1048576*(E x q.num).d ≤ 1048576*(1048576*(E x q.num).v)
  have D : (E x q.num).d=x.d*(x.d*x.d) := by
    rw [←show (RawNumeratorZero.stock x.v x.d q.num).2 = (E x q.num).d by
      exact congrArg Prod.snd (RawNumeratorZero.exact x q.num)]
    simp [q,RawNumeratorZero.stock,Int.mul_assoc]
  rw [stock_exact,D]
  have H : 0 ≤ (2*x.v-x.d)*(2*x.v-x.d) := by
    rcases Int.lt_trichotomy (2*x.v-x.d) 0 with I|I|I
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg I I)
    · simp [I]
    · exact Int.le_of_lt (Int.mul_pos I I)
  rw [Int.mul_assoc 262144]
  have G := Int.mul_nonneg (by decide : (0:Int)≤262144) H
  simp only [Int.mul_add]
  rw [show 1048576*1048576*(x.d*(x.d*x.d)) = 1048576*(1048576*(x.d*(x.d*x.d))) by ac_rfl]
  exact Int.le_add_of_nonneg_left (Int.mul_nonneg (by decide) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt x.pos) G)))

#print axioms homogeneous
#print axioms stock_exact
#print axioms read_lower
end CoefficientPole.NearMissSquare
