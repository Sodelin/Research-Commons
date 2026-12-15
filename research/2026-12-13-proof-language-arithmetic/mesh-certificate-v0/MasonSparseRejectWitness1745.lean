import MasonRationalExecutableGate1745
set_option autoImplicit false
namespace CoefficientPole.MasonSparseRejectWitness
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients last_exact)
open StockPolynomialPacking (Divides)

structure Shared (p q : List Int) where
  row : List Int
  degree : Nat
  positive : 0<degree
  exact : IntegerDegree.Degree (coefficients row) degree
  left : Divides row p
  right : Divides row q

/-- A rejection on TWO KNOWN LIVE inputs returns concrete
    nonconstant common factor and exact quotients. -/
def produce {p q : List Int} (P : Live p) (Q : Live q)
    (E : MasonSparseUnitGuard.test p q=false) : Shared p q := by
  let A := MasonCompactDomain.verified P
  let B := MasonCompactDomain.verified Q
  let T := MasonContentDivisibilities.product_content A.2 B.2
  let M := StockQuotientDegree.recover T.meetLeft P
  have D : 0<M.divisor := Nat.pos_of_ne_zero fun z=>by
    have G := (last_exact _ _).mpr M.divisorExact
    rw [z] at G
    have R := (MasonSparseUnitGuard.empty_of_degree A.2 B.2).mpr G
    have H := (MasonSparseUnitGuard.exact p q).mpr
      ⟨P,Q,(MasonSparseUnitGuard.empty_iff A.2 B.2).mp R⟩
    exact Bool.noConfusion (H.symm.trans E)
  exact ⟨_,M.divisor,D,M.divisorExact,T.meetLeft,T.meetRight⟩

#print axioms produce
end CoefficientPole.MasonSparseRejectWitness
