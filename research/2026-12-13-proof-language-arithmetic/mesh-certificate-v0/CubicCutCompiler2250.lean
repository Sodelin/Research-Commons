import RootChainFromCuts2250
import CubicDerivativeSigns2250
import CubicSimpsonMonotone2250
import RootPanelRecode2240
set_option autoImplicit false
namespace CoefficientPole.CubicCutCompiler2250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open BernsteinRawCubic (row)
open RootChainFromCuts2250 (CellCheck verify)
open MonotoneRootChain2250 (Chain cachedCount compile)
open NamedRootPanel2235 (Panel stock)

/-- Certify a strict orientation without requiring a strict derivative bound.
    The orientation is checked by at most three evaluations of a quadratic. -/
def checkCell (c l q r z : Int) (Z : 0<z) (N : r≠0) :
    CellCheck (row c l q r z Z) :=
  fun a b O =>
    if H : CubicDerivativeSigns2250.check l q r 1 (by decide) a b true = true then
      some ⟨.inl (CubicSimpsonMonotone2250.increasing c l q r z Z a b N
        ((CubicDerivativeSigns2250.checkExact l q r 1 (by decide) a b O true).mp H))⟩
    else if H : CubicDerivativeSigns2250.check l q r 1 (by decide) a b false = true then
      some ⟨.inr (CubicSimpsonMonotone2250.decreasing c l q r z Z a b N
        ((CubicDerivativeSigns2250.checkExact l q r 1 (by decide) a b O false).mp H))⟩
    else none

def chain (c l q r z : Int) (Z : 0<z) (N : r≠0) (a b : Value) (cuts : List Value) :
    Option (Chain (row c l q r z Z) a b) :=
  verify _ (checkCell c l q r z Z N) b cuts a

def count (c l q r z : Int) (Z : 0<z) (N : r≠0) (a b : Value) (cuts : List Value) :
    Option Nat :=
  (chain c l q r z Z N a b cuts).map cachedCount

theorem countSound (c l q r z : Int) (Z : 0<z) (N : r≠0) (a b : Value) (cuts : List Value)
    (n : Nat) (H : count c l q r z Z N a b cuts=some n) :
    Nonempty (FiniteRootCardinality2235.Panel (row c l q r z Z) a b n) :=
  RootChainFromCuts2250.sound _ (checkCell c l q r z Z N) a b cuts n H

theorem canonical_eq (p : Row) (c l q r : Int) (H : (CompactEagerFTC.compact p).num=[c,l,q,r]) :
    row c l q r (CompactEagerFTC.compact p).den (CompactEagerFTC.positive p) =
      CompactEagerFTC.compact p := by
  have K (s : Row) (S : 0<s.den) (J : s.num=[c,l,q,r]) : row c l q r s.den S=s := by
    cases s with
    | mk n z live =>
      change n=[c,l,q,r] at J
      subst n
      rfl
  exact K _ (CompactEagerFTC.positive p) H

def raw (p : Row) (c l q r : Int) (N : r≠0) (H : (CompactEagerFTC.compact p).num=[c,l,q,r])
    (a b : Value) (cuts : List Value) : Option (Panel p a b) :=
  (chain c l q r _ (CompactEagerFTC.positive p) N a b cuts).map fun T =>
    RootPanelRecode2240.recode (fun x => by
      rw [canonical_eq p c l q r H]
      exact CompactEagerFTC.sameRead p x) (compile T)

theorem rawCount (p : Row) (c l q r : Int) (N : r≠0) (H : (CompactEagerFTC.compact p).num=[c,l,q,r])
    (a b : Value) (cuts : List Value) :
    (raw p c l q r N H a b cuts).map stock =
      count c l q r _ (CompactEagerFTC.positive p) N a b cuts := by
  unfold raw count
  cases chain c l q r _ (CompactEagerFTC.positive p) N a b cuts with
  | none => rfl
  | some T =>
    change some (stock (RootPanelRecode2240.recode _ (compile T))) = some (cachedCount T)
    rw [RootPanelRecode2240.stockEq,MonotoneRootChain2250.cachedEq,MonotoneRootChain2250.exactRead]

open MovingWindow (atom)
theorem regression :
    count 0 (-3) 0 1 1 (by decide) (by decide) (atom (-2)) (atom 2) [atom (-1),atom 1] = some 3 ∧
    count 0 (-3) 0 1 1 (by decide) (by decide) (atom (-2)) (atom 2) [] = none ∧
    count 2 (-3) 0 1 1 (by decide) (by decide) (atom (-2)) (atom 2) [atom (-1),atom 1] = none ∧
    count (-1) 0 0 1 1 (by decide) (by decide) (atom 0) (atom 2) [] = some 1 := by decide

#print axioms checkCell
#print axioms countSound
#print axioms rawCount
#print axioms regression
end CoefficientPole.CubicCutCompiler2250
