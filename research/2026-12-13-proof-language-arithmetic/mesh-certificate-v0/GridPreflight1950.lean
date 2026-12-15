import TypedComputedController1945
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace CoefficientPole.GridPreflight
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis compute)
open RationalProgram (need eval)

def positive : Row := ⟨[1,0,1],1,by decide⟩
def linear : Row := ⟨[-1,1],1,by decide⟩
def positiveB : Basis positive.num := (compute positive.num).get (by decide)
def linearB : Basis linear.num := (compute linear.num).get (by decide)

def preflight (p : Row) (B : Basis p.num) (a b : Value) : Int × Int × Int × Nat :=
  let f := FiniteSquarefreeDecision.form B
  let k := MarginScaleTransfer.endpoint_scale (eval f a) (eval f b)
  let n := ComputedGuardBudget.compute B a b k
  let w := max (need a b f (2*n)) (need a b f n)
  (k,n,w,ExecutableStepMesh.fuel w a b)

#eval preflight positive positiveB (atom 0) (atom 2)
#eval preflight linear linearB (atom 0) (atom 2)
end CoefficientPole.GridPreflight
