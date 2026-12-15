import MasonGaussClose1510
import MasonBasisProperties1450
set_option autoImplicit false
namespace CoefficientPole.MasonGaussSigned
open StockPolynomialContent (content)
open MasonRawMultiplicityBasis (Basis powers)
open MasonBasisProperties (Compact)
open MasonNestedPairwise (Each)
open MasonGaussClose (AtomCompiler ActiveCompiler gauss)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open IntegerRowArithmetic (product product_coeff scale_coeff)
open PolynomialPowerWronskian (power)
open IntegerHost (rules)
open SignedOrderCore

structure PosLead (p : List Int) where
  n : Nat
  deg : Degree (coefficients p) n
  lead : 0<coefficients p n

def one : PosLead [1] :=
  ⟨0,((ListDegree.last_exact _ _).mp rfl),by decide⟩

def multiply {p q : List Int} (P : PosLead p) (Q : PosLead q) :
    PosLead (product p q) := by
  refine ⟨P.n+Q.n,FiniteFactorDegrees.product_degree P.deg Q.deg,?_⟩
  rw [product_coeff,CoefficientPole.Degree.top_mul (A:=rules) (p:=coefficients p) (q:=coefficients q) P.deg.1 Q.deg.1]
  exact mulPos P.lead Q.lead

def powerLead {p : List Int} (P : PosLead p) (k : Nat) : PosLead (power p k) :=
  match k with
  | 0 => one
  | n+1 => multiply P (powerLead P n)

def powersLead {rows : List (List Int)} (P : Each Compact rows) (k : Nat) :
    PosLead (powers k rows) :=
  match P with
  | .nil => one
  | .cons p rest => multiply (powerLead ⟨p.degree,p.exact,p.lead⟩ k) (powersLead rest (k+1))

theorem each_content {rows : List (List Int)} (P : Each Compact rows) :
    ∀ p,p∈rows → content p=1 := by
  induction P with
  | nil =>
    intro p h
    cases h
  | cons p t ih =>
    intro r h
    cases h with
    | head => exact p.primitive
    | tail _ h => exact ih _ h

/-- Under the two finite Gauss subroutines, the normalized output has
    no left denominator. The right multiplier is exactly signed content,
    indicated by the leading coefficient of the original row. -/
theorem actual (atoms : AtomCompiler) (first : ActiveCompiler) {p : List Int} {B : Basis p}
    (e : MasonNormalizedBasis.compute p=some B) :
    B.l=1 ∧ B.r.natAbs=content p ∧
      ∃ n, Degree (coefficients p) n ∧ (0<B.r ↔ 0<coefficients p n) := by
  obtain ⟨P⟩ := MasonBasisProperties.actual_compact e
  let Z := powersLead P 1
  have H := MasonGaussClose.primitive_powers (fun {_ _}=>gauss atoms first) B.rows (each_content P) 1
  have M := MasonStockReducedProperties.rawStocks e
  obtain ⟨l,r⟩ := MasonGaussClose.stock_of_primitive_product B M.1 M.2 H
  have e (j : Nat) : coefficients p j=B.r*coefficients (powers 1 B.rows) j := by
    have v := B.coeff j
    rw [scale_coeff,scale_coeff,l,Int.one_mul] at v
    exact v
  refine ⟨l,r,Z.n,⟨?_,?_⟩,?_⟩
  · intro j b
    rw [e,Z.deg.1 j b,Int.mul_zero]
  · rw [e]
    exact IntegerVanishing.product_nonzero B.liveR Z.deg.2
  · rw [e,PairArithmetic.timesComm B.r]
    exact ⟨mulPos Z.lead,reflectPos Z.lead⟩

#print axioms multiply
#print axioms powersLead
#print axioms actual
end CoefficientPole.MasonGaussSigned
