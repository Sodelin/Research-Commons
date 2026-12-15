import EagerBernsteinFTC2100
import RawExactDegree2100
import NormalizeStock2020
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace CoefficientPole.PaddedNearMiss
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open EagerBernsteinFTC (initial check)
open NormalizeStock2020 (normalize)
open WindowBernsteinAlias (widthStock)
open MasonGuardRational (read)
def raw : Row := ⟨[-65537,524288,-1048576,0,0],-1048576,by decide⟩
def wide := normalize raw
def small := RawExactDegree.row wide
def a := atom 0
def b := atom 1
def quarter : Value := ⟨1,4,by decide⟩
theorem normalization : MasonGuardPacket.coefficients wide = MasonGuardPacket.coefficients raw :=
  NormalizeStock2020.sameCoefficients raw
theorem invariant (x : Value) : AdjacentSplice.Same (read small x) (read raw x) :=
  AdjacentSplice.same_trans (RawExactDegree.sameRead wide x) (NormalizeStock2020.sameRead raw x)
theorem tight : (read raw quarter).d = 1048576*(read raw quarter).v := by decide
#eval (initial wide a b,initial small a b)
#eval (widthStock wide a b,widthStock small a b)
#eval (check wide a b 120 125829120 1,check wide a b 120 125829120 2,check small a b 6 6291456 1,check small a b 6 6291456 2,check small a b 120 125829120 2)
theorem controls : initial wide a b = [7864440,-4718472,-4718472,7864440,33030264,70779000] ∧
    initial small a b = [393222,-655354,393222,3538950] := by decide
theorem stocks : widthStock wide a b = 120*1048576 ∧ widthStock small a b = 6*1048576 := by decide
theorem depths : check wide a b 120 125829120 1 = false ∧ check wide a b 120 125829120 2 = true ∧
    check small a b 6 6291456 1 = false ∧ check small a b 6 6291456 2 = true ∧
    check small a b 120 125829120 2 = false := by decide
#print axioms normalization
#print axioms invariant
#print axioms tight
#print axioms controls
#print axioms stocks
#print axioms depths
end CoefficientPole.PaddedNearMiss
