import MasonRationalStockABC1735
set_option autoImplicit false
namespace CoefficientPole.MasonSeparateRationalABC
open MasonRationalStockABC (Pres Same A B C den)
open MasonSparseSupportCheck (Report support)
open ListDegree (coefficients)
open IntegerRowArithmetic (scale scale_coeff)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)

structure Input where
  f : List Int
  fStock : Int
  v : Int
  vStock : Int
  fLive : fStock≠0
  vLive : vStock≠0
  vNZ : v≠0

structure EqInput (P Q : Input) where
  coeff : ∀ k,Q.fStock*coefficients P.f k=P.fStock*coefficients Q.f k
  value : Q.vStock*P.v=P.vStock*Q.v

/-- Forms a common stock using just multiplication, so neither reduced
    denominators nor an integer gcd oracle are needed. -/
def clear (P : Input) : Pres :=
  ⟨scale P.vStock P.f,P.fStock*P.v,P.fStock*P.vStock,
    product_nonzero P.fLive P.vLive,product_nonzero P.fLive P.vNZ⟩

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

theorem recode {P Q : Input} (H : EqInput P Q) : Same (clear P) (clear Q) := by
  constructor
  · intro k
    change (Q.fStock*Q.vStock)*coefficients (scale P.vStock P.f) k =
      (P.fStock*P.vStock)*coefficients (scale Q.vStock Q.f) k
    rw [scale_coeff,scale_coeff,timesComm Q.fStock Q.vStock,timesComm P.fStock P.vStock,
      grid Q.vStock Q.fStock P.vStock (coefficients P.f k),
      grid P.vStock P.fStock Q.vStock (coefficients Q.f k),H.coeff,timesComm Q.vStock P.vStock]
  · change (Q.fStock*Q.vStock)*(P.fStock*P.v) = (P.fStock*P.vStock)*(Q.fStock*Q.v)
    rw [grid Q.fStock Q.vStock P.fStock P.v,grid P.fStock P.vStock Q.fStock Q.v,
      H.value,timesComm Q.fStock P.fStock]

theorem degree_clear (P : Input) {d : Nat} (D : IntegerDegree.Degree (coefficients P.f) d) :
    IntegerDegree.Degree (coefficients (clear P).num) d :=
  (FiniteFactorDegrees.scale_degree _ P.vLive _ _).mpr D

theorem accept (P : Input) {n : Nat} (D : IntegerDegree.Degree (coefficients P.f) (n+1)) :
    ∃ O : Report (A (clear P)) (B (clear P)) (C (clear P)),
      MasonSparseSupportCheck.compute (A (clear P)) (B (clear P)) (C (clear P))=some O ∧
      O.proof.original.da.source=2*(n+1) ∧ O.proof.original.db.source=2*(n+1) ∧
      O.proof.original.dc.source=n+1 :=
  MasonRationalStockABC.accept (clear P) (degree_clear P D)

theorem same_support {P Q : Input} (E : EqInput P Q)
    (U : Report (A (clear P)) (B (clear P)) (C (clear P)))
    (V : Report (A (clear Q)) (B (clear Q)) (C (clear Q))) :
    support U=support V :=
  MasonRationalStockABC.same_support (recode E) U V

private def p : Input := ⟨[2,4],2,6,2,by decide,by decide,by decide⟩
private def q : Input := ⟨[-3,-6],-3,-9,-3,by decide,by decide,by decide⟩

def signedAlias : EqInput p q :=
  ⟨fun k=>by cases k with | zero => rfl | succ k => cases k <;> rfl,rfl⟩

theorem denominatorFixture : den (clear p)=16 ∧ den (clear q)=81 := ⟨rfl,rfl⟩

#print axioms recode
#print axioms accept
#print axioms same_support
#print axioms signedAlias
#print axioms denominatorFixture
end CoefficientPole.MasonSeparateRationalABC
