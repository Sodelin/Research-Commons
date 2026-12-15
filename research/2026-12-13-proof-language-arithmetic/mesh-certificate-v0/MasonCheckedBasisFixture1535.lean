import MasonCheckedBasisAdapter1535
set_option autoImplicit false
namespace CoefficientPole.MasonCheckedBasisAdapter
open ListDegree (coefficients)
open IntegerRowArithmetic (scale)
open MasonRawMultiplicityBasis (Basis powers)

private def noncanonical : Basis [-6,6] :=
  ⟨[[8,-8,0]],
    (by intro q e; cases e with
        | head => rfl
        | tail _ e => cases e),
    .cons .nil .nil,4,-3,by decide,by decide,
    (fun k=>by
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ k => rfl)⟩

theorem noncanonical_fixture :
    let A := audit noncanonical
    (A.canonical.rows,A.canonical.l,A.canonical.r)=([[-1,1]],1,6) := by rfl

theorem noncanonical_raw_fixture :
    (MasonCompactReport.compute [-6,6]).map (fun A=>A.entries)=some [(1,[-1,1])] := by rfl

#print axioms noncanonical_fixture
#print axioms noncanonical_raw_fixture
end CoefficientPole.MasonCheckedBasisAdapter
