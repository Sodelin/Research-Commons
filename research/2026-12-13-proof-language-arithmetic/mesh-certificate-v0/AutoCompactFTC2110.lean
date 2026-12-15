import CompactEagerFTC2105
import RowSignReflection2035
import BernsteinEnvelopeNoChoice2110
set_option autoImplicit false
namespace CoefficientPole.AutoCompactFTC
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (le)
open BernsteinEnvelope2105 (cap Bound)
open CompactEagerFTC (compact Outcome WithFallback)
open BernsteinMaterialized (view)

def init (p : Row) (a b : Value) := EagerBernsteinFTC.initial (compact p) a b

def upper (p : Row) (a b : Value) : Int := cap (view (init p a b)) (compact p).num.length

theorem upperControls (p : Row) (a b : Value) :
    Bound (compact p).num.length (view (init p a b)) (upper p a b) :=
  BernsteinEnvelope2105.initial _ _

theorem upperAllNodes (p : Row) (a b : Value) (path : List Bool) :
    Bound (compact p).num.length
      (BernsteinEnvelope2105.descend (compact p).num.length (view (init p a b)) path)
      (((2:Int)^(compact p).num.length)^path.length * upper p a b) :=
  BernsteinEnvelope2105.automatic path _ _

def runAt (p : Row) (a b : Value) (ab : le a b) (m : Int) (M : 0<m) (fuel : Nat)
    (cs : List Value) : Outcome p a b cs :=
  CompactEagerFTC.run p a b ab m (upper p a b) M fuel cs

def run (p : Row) (a b : Value) (ab : le a b) (fuel : Nat) (cs : List Value) :
    Outcome p a b cs := runAt p a b ab 1 (by decide) fuel cs

def runFallback (p : Row) (a b : Value) (ab : le a b) (fuel : Nat) (cs : List Value) :
    WithFallback p a b cs :=
  CompactEagerFTC.runFallback p a b ab 1 (upper p a b) (by decide) fuel cs

open MovingWindow (atom)
open BernsteinMaterialized (q a0 b0)
def test (d : Nat) :=
  CompactEagerFTC.tag (run q a0 b0 (by decide) d [])
def negTest (d : Nat) :=
  CompactEagerFTC.tag (run (RowSignReflection.reflected q) a0 b0 (by decide) d [])
#eval (test 8,test 9,negTest 9)
#eval (upper q a0 b0, WindowBernsteinAlias.widthStock (compact q) a0 b0)

theorem hardAccepts : CompactEagerFTC.check q a0 b0 1 (upper q a0 b0) 8=true := by decide

theorem hardFTC (cs : List Value) : RawPointFTC.Ordinary q a0 b0 cs :=
  CompactEagerFTC.ordinary (k:=WindowBernsteinAlias.widthStock (compact q) a0 b0)
    (by decide) (by decide) false (by decide) hardAccepts cs

#print axioms hardAccepts
#print axioms hardFTC
#print axioms upperAllNodes
#print axioms run
#print axioms runFallback
end CoefficientPole.AutoCompactFTC
