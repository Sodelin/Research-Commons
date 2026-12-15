import MasonEuclideanTransfer1315
import MasonCoprimeGuardClean1330
set_option autoImplicit false
namespace CoefficientPole.StockLinearClosure
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Divides)
open FinitePolynomialPacking (eval_identical)
open IntegerVanishing (product_nonzero)
open PairArithmetic SignedOrderCore
open ListDegree (coefficients)

/-- A common stock divisor divides every actual polynomial linear combination. -/
def linear {g p q r : List Int} (P : Divides g p) (Q : Divides g q)
    (u v : List Int) (E : ∀ x,eval x r = eval x p*eval x u+eval x q*eval x v) :
    Divides g r where
  stock := P.stock*Q.stock
  live := product_nonzero P.live Q.live
  q := plus (scale Q.stock (product P.q u)) (scale P.stock (product Q.q v))
  exact := by
    apply eval_identifies
    intro x
    have hp := eval_identical _ _ P.exact x
    have hq := eval_identical _ _ Q.exact x
    rw [scale_eval,product_eval] at hp hq
    rw [scale_eval,product_eval,plus_eval,scale_eval,scale_eval,product_eval,product_eval,
      distribute,E,distribute]
    have L : (P.stock * Q.stock) * (eval x p * eval x u) =
        eval x g * (Q.stock * (eval x P.q * eval x u)) := by
      rw [timesComm P.stock Q.stock,slide Q.stock,←slide P.stock,hp,
        slide (eval x g),switch Q.stock (eval x g)]
    have R : (P.stock * Q.stock) * (eval x q * eval x v) =
        eval x g * (P.stock * (eval x Q.q * eval x v)) := by
      rw [slide P.stock,←slide Q.stock,hq,slide (eval x g),switch P.stock (eval x g)]
    rw [L,R]

/-- Nonzero scalar factors are units for stock divisibility, even for a nonunit integer. -/
def clearScale {g p : List Int} {s : Int} (nz : s≠0) (D : Divides g (scale s p)) : Divides g p where
  stock := D.stock*s
  live := product_nonzero D.live nz
  q := D.q
  exact k := by
    have v := D.exact k
    rw [scale_coeff,scale_coeff] at v
    rw [scale_coeff,slide]
    exact v

/-- Two exact cofactors with a nonzero scalar Bézout line make the
    common factor greatest, with no prime/factor inventory. -/
def commonGreatest {d g p q a b : List Int}
    (P : ∀ x,eval x p=eval x g*eval x a)
    (Q : ∀ x,eval x q=eval x g*eval x b)
    (coprime : StockPolynomialPacking.Bezout a b)
    (dp : Divides d p) (dq : Divides d q) : Divides d g := by
  apply clearScale coprime.live
  apply linear dp dq coprime.u coprime.v
  intro x
  have e := eval_identical _ _ coprime.exact x
  rw [plus_eval,product_eval,product_eval] at e
  have scalar (n : Int) : eval x [n] = n := by
    change n+x*0=n
    rw [Int.mul_zero,Int.add_zero]
  rw [scalar] at e
  rw [scale_eval,P x,Q x,slide (eval x g),slide (eval x g),←distribute,e,timesComm]

theorem computed_degree_from_common {g p q a b : List Int} {i j : Nat}
    (P : ∀ x,eval x p=eval x g*eval x a)
    (Q : ∀ x,eval x q=eval x g*eval x b)
    (coprime : StockPolynomialPacking.Bezout a b)
    (dg : IntegerDegree.Degree (coefficients g) i)
    (dc : IntegerDegree.Degree (coefficients (IntegerPseudoEuclid.combine p q).row) j) :
    i=j := by
  have hp : Divides g p := ⟨1,(by intro z; cases z),a,?_⟩
  · have hq : Divides g q := ⟨1,(by intro z; cases z),b,?_⟩
    · exact MasonCoprimeGuardClean.canonical_degree dg dc hp hq (commonGreatest P Q coprime)
    · apply eval_identifies
      intro x
      rw [scale_eval,Int.one_mul,product_eval]
      exact Q x
  · apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval]
    exact P x

#print axioms commonGreatest
#print axioms computed_degree_from_common
#print axioms linear
#print axioms clearScale
end CoefficientPole.StockLinearClosure
