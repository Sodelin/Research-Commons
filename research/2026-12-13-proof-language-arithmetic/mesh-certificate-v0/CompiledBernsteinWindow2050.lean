import WindowBernsteinAlias2050
import BernsteinAffineCompile2050
import RawStockHomogeneous2050
import NormalizeStock2020
set_option autoImplicit false
namespace CoefficientPole.CompiledBernsteinWindow
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinWindow (gap stock low high)
open WindowBernsteinAlias (widthStock represent)
open AdjacentSplice (Same)
open MovingWindow (atom)

def controls (a b : Value) (p : Row) : Nat → Int :=
  BernsteinAffineCompile2050.controls (stock a b) (low a b) (high a b) p.num

theorem alias {p : Row} {a b : Value} (D : 0<p.den) (G : 0<gap a b) (x : Value) :
    Same (represent p a b D G (controls a b p) x) (read p x) :=
  WindowBernsteinAlias.exactAlias D G
    (BernsteinAffineCompile2050.exact (stock a b) (low a b) (high a b) p.num)
    (fun g v d => congrArg Prod.fst (RawStockHomogeneous.scale g v d p.num)) x

theorem ordinary {p : Row} {a b : Value} {k lo hi : Int} {fuel : Nat}
    (D : 0<p.den) (G : 0<gap a b) (K : 0<k) (rev : Bool)
    (B : widthStock p a b≤k*(if rev then -hi else lo))
    (H : BernsteinRecursiveGeneric2040.run p.num.length lo hi (controls a b p) fuel=true)
    (cs : List Value) : RawPointFTC.Ordinary p a b cs :=
  WindowBernsteinAlias.ordinary D G K rev B H (alias D G) cs

theorem ordinaryNormalized {p : Row} {a b : Value} {k lo hi : Int} {fuel : Nat}
    (G : 0<gap a b) (K : 0<k) (rev : Bool)
    (B : widthStock (NormalizeStock2020.normalize p) a b≤k*(if rev then -hi else lo))
    (H : BernsteinRecursiveGeneric2040.run (NormalizeStock2020.normalize p).num.length lo hi
      (controls a b (NormalizeStock2020.normalize p)) fuel=true)
    (cs : List Value) : RawPointFTC.Ordinary p a b cs := by
  have T := ordinary (NormalizeStock2020.positive p) G K rev B H cs
  unfold RawPointFTC.Ordinary at *
  rwa [NormalizeStock2020.sameCoefficients] at T

def q : Row := ⟨[1,0,1,0,1],1,by decide⟩
def a0 : Value := atom (-1)
def b0 : Value := atom 1
def upper : Int := 4*widthStock q a0 b0
def test (fuel : Nat) : Bool := BernsteinRecursiveGeneric2040.run q.num.length 60 upper (controls a0 b0 q) fuel
#eval (test 0,test 1,test 2)
theorem quartic (cs : List Value) : RawPointFTC.Ordinary q a0 b0 cs :=
  ordinary (fuel:=2) (lo:=60) (hi:=upper) (k:=2)
    (by decide) (by decide) (by decide) false (by decide) (by decide) cs

#print axioms alias
#print axioms ordinary
#print axioms ordinaryNormalized
#print axioms quartic
end CoefficientPole.CompiledBernsteinWindow
