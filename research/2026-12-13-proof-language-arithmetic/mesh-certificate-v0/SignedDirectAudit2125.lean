import BernsteinDirectScale2120
import DyadicLeafAudit2120
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096
namespace CoefficientPole.SignedDirectAudit
open MasonGeneralRationalABC (Row)
open AutomaticCapAudit (a b miss)
open BernsteinDirectScale2120 (minControl scaleFor degree controls)
open CompactEagerFTC (check)
open RawRowScale2115 (scale)
open RowSignReflection (reflected)
def neg := reflected miss
def mixed : Row := ⟨[-1,2],1,by decide⟩
def touch : Row := ⟨[1,-4,4],1,by decide⟩
def twoSigns (p : Row) (n : Nat) := (minControl p a b n,minControl (reflected p) a b n)
def andTest (p : Row) (s : Int) (G : 0<s) (n : Nat) : Bool :=
  let z := scale s G p
  check z a b 1 (AutoCompactFTC.upper z a b) n
#eval ((List.range 4).map (twoSigns miss),(List.range 4).map (twoSigns neg))
#eval ((List.range 4).map (twoSigns mixed),(List.range 4).map (twoSigns touch))
#eval (andTest miss 3 (by decide) 2,andTest neg 3 (by decide) 2,andTest (reflected neg) 3 (by decide) 2)
theorem reflectedReg :
    twoSigns miss 2=(24,-1152) ∧ twoSigns neg 2=(-1152,24) ∧
    scaleFor (reflected neg) a b 2=3 ∧ andTest (reflected neg) 3 (by decide) 2=true := by decide
theorem boundaryReg : (List.range 4).map (twoSigns mixed)=[(-2,-2),(-8,-8),(-32,-32),(-128,-128)] ∧
    (List.range 4).map (twoSigns touch)=[(-2,-6),(0,-48),(0,-384),(0,-3072)] := by decide
theorem evaluatedPositive (p : Row) (n : Nat) (u v : Int) (U : 0≤u) (V : 0≤v)
    (P : 0<u+v) (H : 0<minControl p a b n) :
    0 < BernsteinGeneric2035.eval (controls p a b) u v (degree p) := by
  let g := scaleFor p a b n
  have G : 0<g := BernsteinLeafMinimum.leastScale_pos _ _ _ H
  let z := scale g G p
  have C := (BernsteinDirectScale2120.optimal p a b n g G H).mpr (Int.le_refl g)
  change EagerBernsteinFTC.check (CompactEagerFTC.compact z) a b 1
    (BernsteinEnvelope2105.cap (controls z a b) (degree z)) n=true at C
  rw [EagerBernsteinFTC.exact] at C
  have E := (BernsteinRecursiveGeneric2040.sound _ _ C u v U V).1
  change 1*(u+v)^(degree z) ≤ BernsteinGeneric2035.eval (controls z a b) u v (degree z) at E
  have Eq : controls z a b = fun i => g*controls p a b i :=
    funext (BernsteinHomogeneous2120.compact_controls g G p a b)
  rw [Eq,BernsteinDirectScale2120.scaleDegree p g G,BernsteinSplitGeneric2040.scaled,Int.one_mul] at E
  apply Int.lt_of_not_ge
  intro T
  have B := Int.mul_le_mul_of_nonneg_left T (Int.le_of_lt G)
  rw [Int.mul_zero] at B
  exact Int.not_le_of_gt (Int.pow_pos P) (Int.le_trans E B)
theorem noMixed (n : Nat) : minControl mixed a b n ≤ 0 ∧ minControl (reflected mixed) a b n ≤ 0 := by
  constructor
  · exact Int.le_of_not_gt fun h => (by decide : ¬ 0 < BernsteinGeneric2035.eval (controls mixed a b) 1 0 (degree mixed))
      (evaluatedPositive mixed n 1 0 (by decide) (by decide) (by decide) h)
  · exact Int.le_of_not_gt fun h =>
      (by decide : ¬ 0 < BernsteinGeneric2035.eval (controls (reflected mixed) a b) 0 1 (degree (reflected mixed)))
      (evaluatedPositive (reflected mixed) n 0 1 (by decide) (by decide) (by decide) h)
theorem noTouch (n : Nat) : minControl touch a b n ≤ 0 ∧ minControl (reflected touch) a b n ≤ 0 := by
  constructor
  · exact Int.le_of_not_gt fun h => (by decide : ¬ 0 < BernsteinGeneric2035.eval (controls touch a b) 1 1 (degree touch))
      (evaluatedPositive touch n 1 1 (by decide) (by decide) (by decide) h)
  · exact Int.le_of_not_gt fun h =>
      (by decide : ¬ 0 < BernsteinGeneric2035.eval (controls (reflected touch) a b) 1 1 (degree (reflected touch)))
      (evaluatedPositive (reflected touch) n 1 1 (by decide) (by decide) (by decide) h)
#print axioms reflectedReg
#print axioms boundaryReg
#print axioms evaluatedPositive
#print axioms noMixed
#print axioms noTouch
end CoefficientPole.SignedDirectAudit
