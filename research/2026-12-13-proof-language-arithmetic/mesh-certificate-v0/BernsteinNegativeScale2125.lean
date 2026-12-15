import BernsteinDirectScale2120
import BernsteinReflection2125
set_option autoImplicit false
namespace CoefficientPole.BernsteinNegativeScale2125
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open CompactEagerFTC (compact check)
open BernsteinWindow (gap)
open BernsteinEnvelope2105 (cap)
open BernsteinLeafMinimum (leafMin leastScale)
open RawRowScale2115 (scale)
open BernsteinDirectScale2120 (degree controls scaleDegree)
open BernsteinRecursiveGeneric2040 (run)

def signedControls (p : Row) (a b : Value) : Nat → Int := fun i => -controls p a b i

def negMin (p : Row) (a b : Value) (n : Nat) := leafMin (degree p) n (signedControls p a b)

def negScale (p : Row) (a b : Value) (n : Nat) := leastScale (degree p) n (signedControls p a b)

def negCheck (p : Row) (a b : Value) (n : Nat) :=
  check p a b (-cap (controls p a b) (degree p)) (-1) n

private theorem exactNegOfReflect
    (reflect : ∀ d n (c : Nat → Int), run d (-cap c d) (-1) c n =
      run d 1 (cap (fun i => -c i) d) (fun i => -c i) n)
    (p : Row) (a b : Value) (n : Nat) (g : Int) (G : 0<g) :
    negCheck (scale g G p) a b n = true ↔ ((2:Int)^degree p)^n ≤ g*negMin p a b n := by
  unfold negCheck CompactEagerFTC.check
  rw [EagerBernsteinFTC.exact]
  change run (degree (scale g G p)) (-cap (controls (scale g G p) a b) (degree (scale g G p)))
    (-1) (controls (scale g G p) a b) n = true ↔ _
  rw [reflect,BernsteinLower2110.automatic_equivalence,BernsteinLeafScale2120.exactThreshold,
      scaleDegree,Int.mul_one]
  have S : (fun i => -controls (scale g G p) a b i) = fun i => g*signedControls p a b i := by
    funext i
    rw [show controls (scale g G p) a b i = g*controls p a b i from
      BernsteinHomogeneous2120.compact_controls g G p a b i]
    exact (Int.mul_neg ..).symm
  rw [S,BernsteinLeafMinimum.leaf_scale (Int.le_of_lt G)]
  rfl

theorem exactNeg (p : Row) (a b : Value) (n : Nat) (g : Int) (G : 0<g) :
    negCheck (scale g G p) a b n = true ↔ ((2:Int)^degree p)^n ≤ g*negMin p a b n :=
  exactNegOfReflect BernsteinReflection2125.negativeReflect p a b n g G

theorem optimal (p : Row) (a b : Value) (n : Nat) (g : Int) (G : 0<g)
    (P : 0<negMin p a b n) :
    negCheck (scale g G p) a b n=true ↔ negScale p a b n ≤ g :=
  (exactNeg p a b n g G).trans (BernsteinLeafMinimum.leastScale_iff _ _ _ _ P).symm

theorem none (p : Row) (a b : Value) (n : Nat) (g : Int) (G : 0<g)
    (P : negMin p a b n≤0) : negCheck (scale g G p) a b n=false := by
  cases H : negCheck (scale g G p) a b n
  · rfl
  · have A := (exactNeg p a b n g G).mp H
    have Z := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt G) P
    have T := Int.lt_of_lt_of_le (Int.pow_pos (Int.pow_pos (by decide : 0<(2:Int)))) (Int.le_trans A Z)
    exact False.elim (Int.lt_irrefl 0 T)

theorem ordinary (p : Row) (a b : Value) (n : Nat) (W : 0<gap a b)
    (P : 0<negMin p a b n) (cs : List Value) : RawPointFTC.Ordinary p a b cs := by
  let g := negScale p a b n
  have G : 0<g := BernsteinLeafMinimum.leastScale_pos _ _ _ P
  let z := scale g G p
  let k := WindowBernsteinAlias.widthStock (compact z) a b
  have K : 0<k := WindowBernsteinAlias.positive (CompactEagerFTC.positive z) a b
  have C := (optimal p a b n g G P).mpr (Int.le_refl g)
  exact CompactGuardAlias.ordinaryAliased W K true
    (by change k≤k*(-(-1)); rw [Int.neg_neg,Int.mul_one]; exact Int.le_refl k)
    C (RawRowScale2115.sameRead g G p) cs

theorem reflectMin (p : Row) (a b : Value) (n : Nat) :
    BernsteinDirectScale2120.minControl (RowSignReflection.reflected p) a b n = negMin p a b n := by
  unfold BernsteinDirectScale2120.minControl negMin
  change leafMin (compact (RowSignReflection.reflected p)).num.length n
    (CompiledBernsteinWindow.controls a b (compact (RowSignReflection.reflected p))) = _
  rw [BernsteinReflection2125.rowDegree,funext (BernsteinReflection2125.rowControls p a b)]
  rfl

theorem forRunner : ∀ (p : Row) (a b : Value) (n : Nat), 0<gap a b →
    0<BernsteinDirectScale2120.minControl (RowSignReflection.reflected p) a b n →
    ∀ cs, RawPointFTC.Ordinary p a b cs := by
  intro p a b n W H cs
  rw [reflectMin] at H
  exact ordinary p a b n W H cs

open AutomaticCapAudit (miss a b)
def sample : Row := RowSignReflection.reflected miss
theorem fixture : negMin sample a b 2=24 ∧ negScale sample a b 2=3 := by decide
theorem fixtureFTC (cs : List Value) : RawPointFTC.Ordinary sample a b cs :=
  ordinary sample a b 2 (by decide) (by decide) cs
#print axioms forRunner
#print axioms exactNeg
#print axioms ordinary
#print axioms fixtureFTC
end CoefficientPole.BernsteinNegativeScale2125
