import BernsteinTriangleRunner2100
import HigherDegreeNearMiss2100
set_option autoImplicit false
namespace CoefficientPole.TriangleDegreeEight
open HigherDegreeNearMiss (q ctrl reserve hi exactPack)
open MovingWindow (atom)

#eval (BernsteinTriangleRunner.run 9 reserve hi ctrl 1,BernsteinTriangleRunner.run 9 reserve hi ctrl 2)
theorem shallow : BernsteinTriangleRunner.run 9 reserve hi ctrl 1=false := by decide
theorem accepted : BernsteinTriangleRunner.run 9 reserve hi ctrl 2=true := by decide

theorem originalFTC (cs : List ModulusZone.Value) : RawPointFTC.Ordinary q (atom 0) (atom 1) cs := by
  apply CompiledBernsteinFTC.ordinary (fuel:=2) (lo:=reserve) (hi:=hi) (k:=1048576)
    (by decide) (by decide) false (by decide)
  change BernsteinRecursiveGeneric2040.run 9 reserve hi (BernsteinRawCompile.controls q.num) 2=true
  rw [←BernsteinTriangleRunner.packed,exactPack]
  exact accepted

#print axioms shallow
#print axioms accepted
#print axioms originalFTC
end CoefficientPole.TriangleDegreeEight
