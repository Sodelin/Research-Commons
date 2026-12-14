import RationalIntegral
import RationalExamples
set_option autoImplicit false
namespace RationalProgram
namespace CheckIntegral
open ModulusZone (Value)
open SignedOrderCore (positive)
open AdjacentSplice (Same)

def a : Value := ⟨1,2,positive 1⟩
def b : Value := ⟨2,3,positive 2⟩
def expected : Value := ⟨13,135,positive 134⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem literal : Same (estimate a b .input 3) expected := by
  unfold Same
  decide

theorem check : Bracket 3 (positive 2) (estimate a b .input 3)
    (OrdinaryTag.ordinary (graph .input) a b) ∧
    ∀ i, 14 ≤ i → ∀ v, OrdinaryTag.Sum (graph .input) i a b v →
      MovingWindow.Near 6 (estimate a b .input 3) v :=
  whole (a:=a) (b:=b) (f:=.input) (s:=.leaf)
    (show (1:Int)*3 < 2*2 by decide) rfl (positive 2)

#print axioms literal
#print axioms check

-- Diagnostic floors of the approximation, not three-place bounds on the integral.
def floor1000 (x : Value) := (1000*x.v) / x.d
#eval count a b (resolution a b .input 6).toNat
#eval resolution start stop kernel (2*3)
#eval floor1000 (estimate start stop kernel 3)
#eval floor1000 (estimate start stop negative 3)
end CheckIntegral
end RationalProgram
