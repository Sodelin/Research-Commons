import ZeroSeamGlue2255
import ZeroAwareChain2255
import CubicCutCompiler2250
import ZeroSeamCountAudit2255
set_option autoImplicit false
namespace CoefficientPole.ZeroAwareCubic2255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedGraph (constant)
open BernsteinRawCubic (row)
open MovingWindow (atom)
open NamedRootPanel2235 (Panel stock)

theorem glue (p : Row) : ZeroAwareChain2255.Glue p := by
  intro a q b AQ QB L R Z
  refine ⟨constant q,⟨BernsteinLocalMargin2140.rationalCenter ⟨AQ,QB⟩,
    BernsteinConstantZero2200.rational_named_zero p a b q ⟨AQ,QB⟩ Z⟩,?_⟩
  intro X H
  have E := ZeroSeamGlue2255.glueMonotone p AQ QB Z L R H
  exact ⟨E.2,E.1⟩

def checked (p : Row) (test : RootChainFromCuts2250.CellCheck p)
    (a b : Value) (cuts : List Value) : Option (Panel p a b) :=
  (ZeroAwareChain2255.verifyCoalesced p test b cuts a).map (ZeroAwareChain2255.compile p (glue p))

def checkedScore (p : Row) (test : RootChainFromCuts2250.CellCheck p)
    (a b : Value) (cuts : List Value) : Option Nat :=
  (ZeroAwareChain2255.verifyCoalesced p test b cuts a).map ZeroAwareChain2255.score

theorem scoreChecked (p : Row) (test : RootChainFromCuts2250.CellCheck p)
    (a b : Value) (cuts : List Value) :
    (checked p test a b cuts).map stock=checkedScore p test a b cuts := by
  unfold checked checkedScore
  cases ZeroAwareChain2255.verifyCoalesced p test b cuts a with
  | none => rfl
  | some C =>
    change some (ZeroAwareChain2255.count p (glue p) C)=some (ZeroAwareChain2255.score C)
    rw [ZeroAwareChain2255.scoreExact]

theorem scoreSound (p : Row) (test : RootChainFromCuts2250.CellCheck p)
    (a b : Value) (cuts : List Value) (n : Nat) (H : checkedScore p test a b cuts=some n) :
    Nonempty (FiniteRootCardinality2235.Panel p a b n) := by
  unfold checkedScore at H
  cases E : ZeroAwareChain2255.verifyCoalesced p test b cuts a with
  | none => simp [E] at H
  | some C =>
    have I : ZeroAwareChain2255.score C = n := by simpa [E] using H
    rw [←I]
    exact ZeroAwareChain2255.scoreCensus p (glue p) C

def cubic (c l q r z : Int) (Z : 0<z) (N : r≠0) (a b : Value) (cuts : List Value) :
    Option (Panel (row c l q r z Z) a b) :=
  checked _ (CubicCutCompiler2250.checkCell c l q r z Z N) a b cuts

theorem repeatedRegression :
    (cubic 2 (-3) 0 1 1 (by decide) (by decide) (atom (-2)) (atom 2) [atom (-1),atom 1]).map stock =
      some 2 := by decide

theorem tripleRegression :
    (cubic 0 0 0 1 1 (by decide) (by decide) (atom (-1)) (atom 1) [atom 0]).map stock =
      some 1 := by decide

theorem noZeroRegression :
    (cubic 0 (-3) 0 1 1 (by decide) (by decide) (atom (-2)) (atom 2) [atom (-1),atom 1]).map stock =
      some 3 := by decide

private def sameOne : Value := ⟨3,3,by decide⟩
private def sameTwo : Value := ⟨4,2,by decide⟩
theorem aliasRegression :
    (cubic 2 (-3) 0 1 1 (by decide) (by decide) (atom (-2)) (atom 2)
      [atom (-2),atom (-1),atom 1,sameOne,atom 1,sameTwo,atom 2]).map stock=some 2 := by decide

#print axioms aliasRegression
#print axioms glue
#print axioms scoreChecked
#print axioms scoreSound
#print axioms repeatedRegression
#print axioms tripleRegression
#print axioms noZeroRegression
end CoefficientPole.ZeroAwareCubic2255
