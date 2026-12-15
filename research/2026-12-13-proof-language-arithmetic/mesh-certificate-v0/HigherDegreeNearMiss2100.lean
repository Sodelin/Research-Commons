import BernsteinMaterialized2055
import CompiledBernsteinFTC2045
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace CoefficientPole.HigherDegreeNearMiss
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open ModulusZone (Value)
open BernsteinMaterialized (pack view run sound)
open BernsteinRawCompile (controls scale)

/-- Genuine degree eight: (x-1/4)^2(1+x^6)+2^-20. -/
def q : Row := ⟨[65537,-524288,1048576,0,0,0,65536,-524288,1048576],1048576,by decide⟩
def ctrl : List Int :=
  [23782066560,2642774400,-7926871680,-7926871680,2642774400,23782066560,
   55774120320,94466574720,158545054080,428071029120]
def hi : Int := 428071029120
def reserve : Int := 362880

theorem coefficientFactor :
    IntegerRowArithmetic.plus
      (IntegerRowArithmetic.product [65536,-524288,1048576] [1,0,0,0,0,0,1]) [1]=q.num := by decide
theorem exactPack : pack 9 (controls q.num)=ctrl := by decide
theorem stockExact : CompiledBernsteinFTC.normalizedStock q=1048576*reserve := rfl
theorem precision : run 9 reserve hi ctrl 1=false ∧ run 9 reserve hi ctrl 2=true := by decide

def quarter : Value := ⟨1,4,by decide⟩
theorem pointExact : (read q quarter).d=1048576*(read q quarter).v := by decide
theorem noGreater (n : Nat) (h : Int) : run 9 (reserve+1) h ctrl n=false := by
  cases H : run 9 (reserve+1) h ctrl n
  · rfl
  · have V := (sound 9 n H 3 1 (by decide) (by decide)).1
    have B : ¬ (reserve+1)*(3+1)^9 ≤ BernsteinGeneric2035.eval (view ctrl) 3 1 9 := by decide
    exact False.elim (B V)

#eval (run 9 reserve hi ctrl 1, run 9 reserve hi ctrl 2)
#print axioms coefficientFactor
#print axioms exactPack
#print axioms precision
#print axioms pointExact
#print axioms noGreater
end CoefficientPole.HigherDegreeNearMiss
