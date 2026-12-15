import MasonDerivativeStrip1350
import MasonRosterShape1345
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CoefficientPole.MasonMixedStrip
open StockDerivativeStrip (run snapshots Trace)
open IntegerRowArithmetic (product scale)
open ListDegree (lastDegree coefficients)
open MasonCertificateCheck (sameRows sameRows_exact)

def layerRows {p endRow : List Int} {n h : Nat} (trace : Trace p n endRow h) : List (List Int) :=
  match trace with
  | .stop _ => []
  | .hop _ C _ T => C.original.q :: layerRows T
termination_by structural trace

def source : List Int := [1,-1,-1,1]
def first : List Int := (ActualStockGcd.derivativeCommon source).original.q
def left : List Int := [1,-1]
def right : List Int := [1,1]

theorem actual_chain :
    (run source).map (fun z=>snapshots z.2.trace) = some [3,1,0] := by rfl
theorem actual_first : first = [72,0,-72] := by rfl

theorem source_shape : ∀ k, coefficients source k =
    coefficients (product (product left left) right) k :=
  (sameRows_exact _ _).mp (by decide)

theorem first_composite : ∀ k, coefficients first k =
    coefficients (product (scale 72 left) right) k :=
  (sameRows_exact _ _).mp (by decide)

theorem factor_positive : lastDegree (scale 72 left)=some 1 ∧ lastDegree right=some 1 :=
  ⟨rfl,rfl⟩

theorem distinct_roots :
    IntegerSynthetic.eval 1 left = 0 ∧ IntegerSynthetic.eval 1 right ≠ 0 ∧
    IntegerSynthetic.eval (-1) right = 0 ∧ IntegerSynthetic.eval (-1) left ≠ 0 :=
  by decide

theorem emitted_head :
    ((run source).map (fun z => (layerRows z.2.trace).head?)) = some (some first) := by rfl

#print axioms actual_chain
#print axioms actual_first
#print axioms source_shape
#print axioms first_composite
#print axioms factor_positive
#print axioms distinct_roots
#print axioms emitted_head
end CoefficientPole.MasonMixedStrip
