import BernsteinLeafScale2120
import AdaptiveReserve2115
set_option autoImplicit false
namespace CoefficientPole.BernsteinDirectScale2120
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open CompactEagerFTC (compact check)
open BernsteinWindow (gap)
open BernsteinEnvelope2105 (cap)
open BernsteinLeafMinimum (leafMin leastScale)
open RawRowScale2115 (scale)

def degree (p : Row) := (compact p).num.length
def controls (p : Row) (a b : Value) := CompiledBernsteinWindow.controls a b (compact p)

theorem scaleDegree (p : Row) (g : Int) (G : 0<g) :
    degree (scale g G p) = degree p := by
  unfold degree CompactEagerFTC.compact
  change (RawExactDegree.compact (NormalizeStock2020.normalize (scale g G p)).num).length = _
  rw [BernsteinHomogeneous2120.normalize_num_scale g G p,
      BernsteinHomogeneous2120.compactScale g (Int.ne_of_gt G),List.length_map]
  rfl

def minControl (p : Row) (a b : Value) (n : Nat) :=
  leafMin (degree p) n (controls p a b)
def scaleFor (p : Row) (a b : Value) (n : Nat) :=
  leastScale (degree p) n (controls p a b)

theorem exactCheck (p : Row) (a b : Value) (n : Nat) (g : Int) (G : 0<g) :
    check (scale g G p) a b 1 (cap (controls (scale g G p) a b) (degree (scale g G p))) n = true ↔
      ((2:Int)^(degree p))^n ≤ g*minControl p a b n := by
  unfold CompactEagerFTC.check
  rw [EagerBernsteinFTC.exact]
  change BernsteinRecursiveGeneric2040.run (degree (scale g G p)) 1
    (cap (controls (scale g G p) a b) (degree (scale g G p))) (controls (scale g G p) a b) n = true ↔ _
  rw [BernsteinLower2110.automatic_equivalence, BernsteinLeafScale2120.exactThreshold,
      scaleDegree p g G, Int.mul_one]
  have S : controls (scale g G p) a b = fun i => g*controls p a b i :=
    funext (BernsteinHomogeneous2120.compact_controls g G p a b)
  rw [S,BernsteinLeafMinimum.leaf_scale (Int.le_of_lt G)]
  rfl

theorem optimal (p : Row) (a b : Value) (n : Nat) (g : Int) (G : 0<g)
    (P : 0<minControl p a b n) :
    check (scale g G p) a b 1 (cap (controls (scale g G p) a b) (degree (scale g G p))) n = true ↔
      scaleFor p a b n ≤ g :=
  (exactCheck p a b n g G).trans (BernsteinLeafMinimum.leastScale_iff _ _ _ _ P).symm

theorem ordinary (p : Row) (a b : Value) (n : Nat) (W : 0<gap a b)
    (P : 0<minControl p a b n) (cs : List Value) : RawPointFTC.Ordinary p a b cs := by
  let g := scaleFor p a b n
  have G : 0<g := BernsteinLeafMinimum.leastScale_pos _ _ _ P
  let z := scale g G p
  let k := WindowBernsteinAlias.widthStock (compact z) a b
  have K : 0<k := WindowBernsteinAlias.positive (CompactEagerFTC.positive z) a b
  have C := (optimal p a b n g G P).mpr (Int.le_refl g)
  exact CompactGuardAlias.ordinaryAliased W K false (by change k≤k*1; rw [Int.mul_one]; exact Int.le_refl k) C (RawRowScale2115.sameRead g G p) cs

open AutomaticCapAudit (miss a b)
theorem fixture : minControl miss a b 2=24 ∧ scaleFor miss a b 2=3 := by decide
theorem fixtureFTC (cs : List Value) : RawPointFTC.Ordinary miss a b cs :=
  ordinary miss a b 2 (by decide) (by decide) cs
#print axioms exactCheck
#print axioms ordinary
#print axioms fixtureFTC
end CoefficientPole.BernsteinDirectScale2120
