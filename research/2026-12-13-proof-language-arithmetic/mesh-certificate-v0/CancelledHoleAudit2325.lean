import DoubleRootAudit2240
import RawNumeratorZero2005
import HybridExact2205
set_option autoImplicit false
namespace CoefficientPole.CancelledHoleAudit2325
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonLiteralRationalLcm (QDiv)
open AdjacentSplice (Same same_trans)

open RationalProgram (inv)
open PolynomialDecisionNamed2200 (NamedRoot)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedGraph (constant)

def oldNum : Row := ⟨[-1,0,1],1,by decide⟩
def oldDen : Row := ⟨[-1,1],1,by decide⟩
def reducedNum : Row := ⟨[1,1],1,by decide⟩
def one : Row := ⟨[1],1,by decide⟩

def factNum : QDiv oldDen oldNum := ⟨reducedNum,fun _ => rfl⟩
def factDen : QDiv oldDen oldDen := ⟨one,fun _ => rfl⟩

theorem cancel_mul_inv (u z : Value) (H : u.v≠0) : Same (RealLinear.mul (RealLinear.mul u z) (inv u)) z := by
  by_cases P : 0<u.v
  · simp only [inv,dif_pos P]
    change (u.v*z.v*u.d)*z.d = z.v*(u.d*z.d*u.v)
    ac_rfl
  · have N : 0< -u.v := Int.neg_pos_of_neg ((by omega : u.v < 0))
    simp only [inv,dif_neg P,dif_pos N]
    change (u.v*z.v*(-u.d))*z.d = z.v*(u.d*z.d*(-u.v))
    simp only [Int.mul_neg,Int.neg_mul]
    congr 1
    ac_rfl

def quotientValue (n d : Row) (x : Value) := RealLinear.mul (read n x) (inv (read d x))

theorem reduced_read (x : Value) (H : (read oldDen x).v≠0) :
    Same (quotientValue oldNum oldDen x) (read reducedNum x) :=
  same_trans (CubicTiltFTC.prod (MasonGuardRational.literal factNum x) rfl)
    (cancel_mul_inv (read oldDen x) (read reducedNum x) H)

theorem original_den_zero : (read oldDen (atom 1)).v=0 := by decide
theorem both_original_zero :
    (read oldNum (atom 1)).v=0 ∧ (read oldDen (atom 1)).v=0 := by decide
theorem reduced_value : Same (read reducedNum (atom 1)) (atom 2) := rfl
theorem raw_total_is_not_extension : ¬Same (quotientValue oldNum oldDen (atom 1)) (atom 2) := by
  unfold quotientValue AdjacentSplice.Same
  decide

theorem no_original_guard (n : Nat) (cs : List Value) :
    (BernsteinPrunedRawFTC2140.run oldDen (atom 0) (atom 2) (by decide) n cs).hasGuard=false :=
  BernsteinConstantZero2200.rational_no_pruned oldDen (atom 0) (atom 2) (atom 1)
    (by decide) (by decide) (by constructor <;> decide) original_den_zero cs n

theorem unit_guard :
    HybridExact2205.precheck one (atom 0) (atom 2) (by decide) 0=true := by decide

theorem residual_named :
    RootAt oldDen (atom 0) (atom 2) (constant (atom 1)) ∧
    ¬NamedRoot one (atom 0) (atom 2) := by
  have I : PoleFixture.In (atom 0) (atom 2) (atom 1) := by constructor <;> decide
  refine ⟨⟨BernsteinLocalMargin2140.rationalCenter I,
    BernsteinConstantZero2200.rational_named_zero oldDen _ _ _ I original_den_zero⟩,?_⟩
  obtain ⟨k,K,N,_⟩ := HybridExact2205.certPrefix one (atom 0) (atom 2) (by decide) 0 unit_guard
  exact (PolynomialDecisionNamed2200.exact one (atom 0) (atom 2) (by decide)).mpr ⟨k,K,N⟩


def nearOne (n : Nat) : Value := ⟨(n:Int)+2,(n:Int)+1,by omega⟩

theorem residual_witness (n : Nat) :
    PoleFixture.In (atom 1) (atom 2) (nearOne n) ∧
    (read oldDen (nearOne n)).v≠0 ∧
    Same (quotientValue one oldDen (nearOne n)) (atom ((n:Int)+1)) := by
  let t := (n:Int)+1
  have T : 0<t := by omega
  have P : (read oldDen (nearOne n)).v=t := by
    simp only [oldDen, MasonGuardRational.read, MasonGuardRational.E,nearOne,
      List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
      Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero,Int.neg_mul]
    change (t+1)*t + -(t*t) = t
    rw [Int.add_mul,Int.one_mul]
    omega
  have Q : (read oldDen (nearOne n)).d=t*t := by
    simp only [oldDen, MasonGuardRational.read, MasonGuardRational.E,nearOne,
      List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
      Int.mul_one,Int.one_mul]
    rfl
  refine ⟨⟨?_,?_⟩,by rw [P]; exact Int.ne_of_gt T,?_⟩
  · unfold WindowSlope.le atom nearOne
    simp only [Int.one_mul,Int.mul_one]
    omega
  · unfold WindowSlope.le atom nearOne
    simp only [Int.one_mul,Int.mul_one]
    omega
  have U : 0<(read oldDen (nearOne n)).v := by rwa [P]
  unfold quotientValue inv
  rw [dif_pos U]
  change ((read one (nearOne n)).v * (read oldDen (nearOne n)).d) * 1 =
    t*((read one (nearOne n)).d * (read oldDen (nearOne n)).v)
  rw [P,Q]
  simp only [one, MasonGuardRational.read, MasonGuardRational.E,nearOne,
    List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero]
  ac_rfl

#print axioms residual_witness
#print axioms reduced_read
#print axioms reduced_value
#print axioms no_original_guard
#print axioms residual_named
end CoefficientPole.CancelledHoleAudit2325
