import BernsteinGeneric2035
import RawNumeratorZero2005
set_option autoImplicit false
namespace CoefficientPole.QuarticControlAudit
open BernsteinGeneric2035 (eval check quartic)
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open MovingWindow (atom)

def q : Row := ⟨[16,-56,132,-152,76],1,by decide⟩

def powerStock (d v : Int) : Int :=
  16*d*d*d*d - 56*v*d*d*d + 132*v*v*d*d - 152*v*v*v*d + 76*v*v*v*v

private theorem pull (a b c d k : Int) : a*(b*(c*(d*k)))=k*(a*(b*(c*d))) := by ac_rfl

theorem controls_eval (d v : Int) :
    eval quartic (d-v) v 4 = powerStock d v := by
  simp only [eval,quartic]
  change (d-v)*((d-v)*((d-v)*((d-v)*16+v*2)+v*((d-v)*2+v*10))+
    v*((d-v)*((d-v)*2+v*10)+v*((d-v)*10+v*2)))+
    v*((d-v)*((d-v)*((d-v)*2+v*10)+v*((d-v)*10+v*2))+
    v*((d-v)*((d-v)*10+v*2)+v*((d-v)*2+v*16))) = powerStock d v
  simp only [powerStock,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [pull d d d v 56, pull d d v v 132, pull d v v v 152, pull v v v v 76,
    pull d d d v 16, pull d d v v 16, pull d v v v 16, pull v v v v 16,
    pull d d d v 2, pull d d v v 2, pull d v v v 2,pull v v v v 2,
    pull d d v v 10,pull d v v v 10,pull v v v v 10]
  omega

theorem horner_stock (x : Value) :
    (E x q.num).v = x.d*powerStock x.d x.v ∧ (E x q.num).d = x.d*x.d*x.d*x.d*x.d := by
  have Z := RawNumeratorZero.exact x q.num
  have A := congrArg Prod.fst Z
  have B := congrArg Prod.snd Z
  change (RawNumeratorZero.stock x.v x.d q.num).1=(E x q.num).v at A
  change (RawNumeratorZero.stock x.v x.d q.num).2=(E x q.num).d at B
  rw [←A,←B]
  simp only [q, RawNumeratorZero.stock,Int.mul_one,Int.mul_zero,Int.zero_add,powerStock]
  constructor
  · simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [show x.v*(x.d*(x.d*(x.d*(x.d*(-56))))) =
      -(x.v*(x.d*(x.d*(x.d*(x.d*56))))) by simp only [Int.mul_neg],
      show x.v*(x.v*(x.v*(x.d*(x.d*(-152))))) =
      -(x.v*(x.v*(x.v*(x.d*(x.d*152))))) by simp only [Int.mul_neg]]
    omega
  · simp only [Int.mul_assoc]

theorem control_reads (x : Value) :
    (read q x).v = x.d*eval quartic (x.d-x.v) x.v 4 := by
  change (1:Int)*(E x q.num).v=_
  rw [Int.one_mul,(horner_stock x).1,controls_eval]

theorem rawBounds (x : Value) (I : PoleFixture.In (atom 0) (atom 1) x) :
    2*(read q x).d ≤ (read q x).v ∧ (read q x).v ≤ 16*(read q x).d := by
  have V : 0≤x.v := by simpa [WindowSlope.le,atom] using I.1
  have U : 0≤x.d-x.v := by
    have T : x.v≤x.d := by simpa [WindowSlope.le,atom] using I.2
    omega
  have R := BernsteinGeneric2035.quarticBounds U V
  rw [show x.d-x.v+x.v=x.d by omega] at R
  have A := Int.mul_le_mul_of_nonneg_left R.1 (Int.le_of_lt x.pos)
  have B := Int.mul_le_mul_of_nonneg_left R.2 (Int.le_of_lt x.pos)
  have D : (read q x).d = x.d^4*x.d := by
    change (1:Int)*1*(E x q.num).d=_
    rw [(horner_stock x).2]
    simp only [Int.one_mul,Int.pow_succ,Int.pow_zero]
  rw [D,control_reads]
  exact ⟨by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using A,
    by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using B⟩

theorem upperOutside : 16*(read q (atom 2)).d < (read q (atom 2)).v := by decide

def negativeStock : Row := ⟨q.num,-1,by decide⟩
theorem signFlipsAtMid :
    0 < (read q ⟨1,2,by decide⟩).v ∧ (read negativeStock ⟨1,2,by decide⟩).v<0 := by decide

#print axioms rawBounds
#print axioms upperOutside
#print axioms signFlipsAtMid
#print axioms controls_eval
#print axioms horner_stock
#print axioms control_reads
end CoefficientPole.QuarticControlAudit
