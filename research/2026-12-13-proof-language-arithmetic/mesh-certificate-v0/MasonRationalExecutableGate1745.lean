import MasonSparseUnitGuard1745
set_option autoImplicit false
namespace CoefficientPole.MasonRationalExecutableGate
open MasonGeneralRationalABC
open IntegerPseudoEuclid (combine constant_bezout)
open IntegerRowArithmetic (plus)
open ListDegree (lastDegree last_exact)
open MasonCertificateCheck (sameRows sameRows_exact)
open StockPolynomialPacking (Bezout)

def degreeTest (T : Triple) : Bool :=
  match lastDegree T.a.num,lastDegree T.b.num,lastDegree T.c.num with
  | some i,some j,some _ => decide (0<i+j)
  | _,_,_ => false

theorem degree_exact (T : Triple) : degreeTest T=true ↔ ∃ i j k : Nat,
    lastDegree T.a.num=some i ∧ lastDegree T.b.num=some j ∧ lastDegree T.c.num=some k ∧ 0<i+j := by
  constructor
  · intro H
    unfold degreeTest at H
    split at H
    · rename_i i j k A B C
      exact ⟨i,j,k,A,B,C,of_decide_eq_true H⟩
    · exact False.elim (Bool.noConfusion H)
  · rintro ⟨i,j,k,A,B,C,D⟩
    unfold degreeTest
    rw [A,B,C]
    exact decide_eq_true D

/-- Three actual, independent tests with no supplied degree, factor or
    Bézout witness. Coprimality here is stocked, not integer-content unit. -/
def test (T : Triple) : Bool :=
  (sameRows (C T) (plus (A T) (B T)) && MasonSparseUnitGuard.test T.a.num T.b.num) && degreeTest T

theorem criterion (T : Triple) : test T=true ↔ Criterion T := by
  unfold test
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff,sameRows_exact,←sum_iff,
    MasonSparseUnitGuard.exact,degree_exact]
  constructor
  · rintro ⟨⟨H,_,_,B⟩,D⟩
    exact ⟨H,B,D⟩
  · rintro ⟨H,B,i,j,k,I,J,K,P⟩
    exact ⟨⟨H,⟨i,((last_exact _ _).mp I).2⟩,⟨j,((last_exact _ _).mp J).2⟩,B⟩,i,j,k,I,J,K,P⟩

theorem exact (T : Triple) : test T=true ↔ ∃ O,compute T=some O :=
  (criterion T).trans (MasonGeneralRationalABC.exact T).symm

/-- A passing dictionary test constructs actual numerator Bézout
    coefficients, rather than returning only a proposition. -/
def receipt (T : Triple) (H : test T=true) : Bezout T.a.num T.b.num :=
  let P := (criterion T).mp H
  constant_bezout _ _ ((last_exact _ _).mp ((MasonCoprimeGuardClean.exact_guard _ _).mpr P.2.1))

private def pass : Triple :=
  ⟨⟨[0,2],1,by decide⟩,⟨[2,2],1,by decide⟩,⟨[2,4],1,by decide⟩⟩
private def shared : Triple :=
  ⟨⟨[0,2],1,by decide⟩,⟨[0,4],1,by decide⟩,⟨[0,6],1,by decide⟩⟩

#eval test pass
#eval test shared
#print axioms degree_exact
#print axioms criterion
#print axioms exact
#print axioms receipt
end CoefficientPole.MasonRationalExecutableGate
