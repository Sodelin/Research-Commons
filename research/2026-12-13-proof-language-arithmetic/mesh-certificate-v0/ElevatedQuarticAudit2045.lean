import BernsteinRecursiveGeneric2040
import RawNumeratorZero2005
set_option autoImplicit false
namespace CoefficientPole.ElevatedQuarticAudit
open BernsteinRecursiveGeneric2040 (quartic run sound)
open BernsteinGeneric2035 (eval)
open MasonGuardRational (E)
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)

def q : Row := ⟨[65537,-524288,1048580,-8,4],1048576,by decide⟩
def minimalRow : Row := ⟨[65537,-524288,1048576],1048576,by decide⟩
theorem correctedRow : IntegerRowArithmetic.plus minimalRow.num [0,0,4,-8,4] = q.num := by decide

private theorem pull (a b c d k : Int) : a*(b*(c*(d*k)))=k*(a*(b*(c*d))) := by ac_rfl

theorem degreeElevation (u v : Int) :
    eval quartic u v 4 = 6*(u+v)*(u+v)*BernsteinMidpoint2005.p BernsteinRecursive2010.offCenter u v + 24*u*u*v*v := by
  simp only [eval,quartic]
  change u*(u*(u*(u*393222+v*(-393210))+v*(u*(-393210)+v*(-131062)))+
    v*(u*(u*(-393210)+v*(-131062))+v*(u*(-131062)+v*1179654)))+
    v*(u*(u*(u*(-393210)+v*(-131062))+v*(u*(-131062)+v*1179654))+
    v*(u*(u*(-131062)+v*1179654)+v*(u*1179654+v*3538950))) = _
  simp only [BernsteinRecursive2010.offCenter,BernsteinMidpoint2005.p,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [pull u u u u 393222,pull u u u v (-393210),pull u u v v (-131062),
    pull u v v v 1179654,pull v v v v 3538950,pull u u u u 65537,pull u u u v 65537,
    pull u u v v 65537,pull u u u v (-196607),pull u u v v (-196607),
    pull u v v v (-196607),pull u u v v 589825,pull u v v v 589825,pull v v v v 589825,
    pull u u u u (6*65537),pull u u u v (6*65537),pull u u v v (6*65537),
    pull u u u v (6*(-196607)),pull u u v v (6*(-196607)),pull u v v v (6*(-196607)),
    pull u u v v (6*589825),pull u v v v (6*589825),pull v v v v (6*589825),pull u u v v 24]
  omega

theorem marginalDepth : run 4 6 3538950 quartic 1=false ∧ run 4 6 3538950 quartic 2=true := ⟨rfl,rfl⟩

theorem noGreaterMargin {n : Nat} (hi : Int) : run 4 7 hi quartic n=false := by
  cases H : run 4 7 hi quartic n
  · rfl
  · have V := (sound 4 n H 3 1 (by decide) (by decide)).1
    have X : ¬ (7*(3+1)^4 ≤ eval quartic 3 1 4) := by decide
    exact False.elim (X V)

#print axioms correctedRow
#print axioms degreeElevation
#print axioms marginalDepth
#print axioms noGreaterMargin
end CoefficientPole.ElevatedQuarticAudit
