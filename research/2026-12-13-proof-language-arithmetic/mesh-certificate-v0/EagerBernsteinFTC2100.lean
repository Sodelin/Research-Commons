import BernsteinEager2100
import TriangleDegreeEight2100
set_option autoImplicit false
namespace CoefficientPole.EagerBernsteinFTC
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinWindow (stock low high gap)
open WindowBernsteinAlias (widthStock)
open BernsteinMaterialized (view)

def initial (p : Row) (a b : Value) : List Int :=
  (BernsteinEager2100.compile (stock a b) (low a b) (high a b) p.num).toList

theorem size (p : Row) (a b : Value) : (initial p a b).length=p.num.length+1 := by
  rw [initial,Array.length_toList,BernsteinEager2100.size]

theorem slot (p : Row) (a b : Value) (i : Nat) (I : i≤p.num.length) :
    view (initial p a b) i=CompiledBernsteinWindow.controls a b p i := by
  unfold view initial
  rw [Array.getElem?_toList]
  exact BernsteinEager2100.slot (stock a b) (low a b) (high a b) p.num i I

def check (p : Row) (a b : Value) (lo hi : Int) (fuel : Nat) : Bool :=
    BernsteinTriangleRunner.run p.num.length lo hi (initial p a b) fuel

theorem exact (p : Row) (a b : Value) (lo hi : Int) (fuel : Nat) :
    check p a b lo hi fuel =
    BernsteinRecursiveGeneric2040.run p.num.length lo hi (CompiledBernsteinWindow.controls a b p) fuel :=
  BernsteinTriangleRunner.exact _ _ _ _ _ _ (size p a b) (slot p a b)

theorem ordinary {p : Row} {a b : Value} {k lo hi : Int} {fuel : Nat}
    (D : 0<p.den) (G : 0<gap a b) (K : 0<k) (rev : Bool)
    (B : widthStock p a b≤k*(if rev then -hi else lo))
    (H : check p a b lo hi fuel=true) (cs : List Value) : RawPointFTC.Ordinary p a b cs :=
  CompiledBernsteinWindow.ordinary D G K rev B (by rwa [←exact]) cs

open HigherDegreeNearMiss (q reserve hi)
open MovingWindow (atom)
#eval (check q (atom 0) (atom 1) reserve hi 1, check q (atom 0) (atom 1) reserve hi 2)

theorem degreeEight (cs : List Value) : RawPointFTC.Ordinary q (atom 0) (atom 1) cs :=
  ordinary (fuel:=2) (lo:=reserve) (hi:=hi) (k:=1048576)
    (by decide) (by decide) (by decide) false (by decide) (by decide) cs

#print axioms exact
#print axioms ordinary
#print axioms degreeEight
end CoefficientPole.EagerBernsteinFTC
