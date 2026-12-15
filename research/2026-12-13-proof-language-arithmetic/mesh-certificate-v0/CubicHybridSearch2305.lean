import HybridRootChain2305
import HybridExact2205
set_option autoImplicit false
namespace CoefficientPole.CubicHybridSearch2305
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (le)
open BernsteinRawCubic (row)
open HybridRootChain2305 (CellCheck generatedCount Chain)
open NamedRootPanel2235 (stock)

def withGuard (p : Row) (mono : RootChainFromCuts2250.CellCheck p) : CellCheck p :=
  fun a b O =>
    if H : HybridExact2205.precheck p a b O 0 = true then
      some (.guard (by
        obtain ⟨k,K,N,_⟩ := HybridExact2205.certPrefix p a b O 0 H
        exact (PolynomialDecisionNamed2200.exact p a b O).mpr ⟨k,K,N⟩))
    else (mono a b O).map (fun C => .mono C.down)

def run (c l q r z : Int) (Z : 0<z) (N : r≠0) (d : Nat) (a b : Value) (O : le a b) :
    Option Nat :=
  generatedCount _ (withGuard _ (CubicCutCompiler2250.checkCell c l q r z Z N)) d a b O

theorem sound (c l q r z : Int) (Z : 0<z) (N : r≠0) (d : Nat) (a b : Value) (O : le a b) (n : Nat)
    (H : run c l q r z Z N d a b O=some n) :
    Nonempty (FiniteRootCardinality2235.Panel (row c l q r z Z) a b n) :=
  HybridRootChain2305.generatedSound _ (withGuard _ (CubicCutCompiler2250.checkCell c l q r z Z N)) d a b O n H

open MovingWindow (atom)
theorem automaticFixture :
    run 1 (-2) 0 1 1 (by decide) (by decide) 5 (atom (-2)) (atom 2) (by decide)=some 3 := by
  decide

theorem shallowIsNotZero :
    run 1 (-2) 0 1 1 (by decide) (by decide) 0 (atom (-2)) (atom 2) (by decide)=none := by
  decide

theorem fixtureCensus :
    Nonempty (FiniteRootCardinality2235.Panel (row 1 (-2) 0 1 1 (by decide)) (atom (-2)) (atom 2) 3) :=
  sound 1 (-2) 0 1 1 (by decide) (by decide) 5 _ _ (by decide) _ automaticFixture

theorem automaticSevenLeaves :
    ((HybridRootChain2305.search _ (withGuard _ (CubicCutCompiler2250.checkCell
      1 (-2) 0 1 1 (by decide) (by decide))) 5 (atom (-2)) (atom 2) (by decide)).map
      HybridRootChain2305.leafCount)=some 7 := by decide

#print axioms automaticSevenLeaves
#print axioms withGuard
#print axioms sound
#print axioms automaticFixture
#print axioms shallowIsNotZero
#print axioms fixtureCensus
end CoefficientPole.CubicHybridSearch2305
