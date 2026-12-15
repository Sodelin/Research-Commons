import BernsteinRawCompile2045
import AdaptiveBernsteinAlias2045
set_option autoImplicit false
namespace CoefficientPole.CompiledBernsteinFTC
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open AdjacentSplice (Same)
open BernsteinRawCompile (scale controls)
open AdaptiveBernsteinAlias (represent)

def normalizedStock (p : Row) : Int := scale p.num*p.den

theorem positive (p : Row) (D : 0<p.den) : 0<normalizedStock p :=
  Int.mul_pos (BernsteinRawCompile.scale_pos p.num) D

theorem alias (p : Row) (D : 0<p.den) (x : Value) :
    Same (represent p.num.length (controls p.num) (normalizedStock p) (positive p D) x) (read p x) := by
  unfold Same represent normalizedStock MasonGuardRational.read RealLinear.mul
  change BernsteinGeneric2035.eval (controls p.num) (x.d-x.v) x.v p.num.length *
      (p.den*p.den*(E x p.num).d) =
    p.den*(E x p.num).v*(scale p.num*p.den*x.d^p.num.length)
  rw [BernsteinRawCompile.exact,show x.d-x.v+x.v=x.d by omega,RawNumeratorZero.exact]
  have J := congrArg Prod.snd (RawNumeratorZero.exact x p.num)
  change (RawNumeratorZero.stock x.v x.d p.num).2=(E x p.num).d at J
  rw [←J,BernsteinRawCompile.denom]
  ac_rfl

theorem ordinary {p : Row} {fuel : Nat} {lo hi k : Int} (D : 0<p.den)
    (K : 0<k) (reverse : Bool) (L : normalizedStock p≤k*(if reverse then -hi else lo))
    (H : BernsteinRecursiveGeneric2040.run p.num.length lo hi (controls p.num) fuel=true)
    (cs : List Value) : RawPointFTC.Ordinary p (atom 0) (atom 1) cs :=
  AdaptiveBernsteinAlias.ordinary (positive p D) K reverse L H (alias p D) cs

def q : Row := AdaptiveBernsteinAlias.fixture
def budget : Int := 1048576
def check (n : Nat) : Bool :=
  BernsteinRecursiveGeneric2040.run q.num.length 720 424675200 (controls q.num) n
#eval (check 1,check 2,check 3)
theorem quartic (cs : List Value) : RawPointFTC.Ordinary q (atom 0) (atom 1) cs :=
  ordinary (fuel:=3) (lo:=720) (hi:=424675200) (k:=1048576)
    (by decide) (by decide) false (by decide) (by decide) cs
#print axioms alias
#print axioms ordinary
#print axioms quartic
end CoefficientPole.CompiledBernsteinFTC
