import MasonGaussActual1510
set_option autoImplicit false
namespace CoefficientPole.MasonSignedContentReadout
open StockPolynomialContent (content)
open MasonRawMultiplicityBasis (Basis powers)
open ListDegree (coefficients lastDegree last_exact)
open IntegerRowArithmetic (scale scale_coeff)
open IntegerPseudoEuclid (Live)

def signed (p : List Int) : Int :=
  match lastDegree p with
  | none => 0
  | some n => if 0<coefficients p n then Int.ofNat (content p) else -(Int.ofNat (content p))

private theorem fromSign {r a : Int} {m : Nat} (h : r.natAbs=m)
    (E : (0<r) ↔ (0<a)) :
    r = if 0<a then Int.ofNat m else -(Int.ofNat m) := by
  by_cases P : 0<a
  · rw [if_pos P,←h]
    exact Int.eq_natAbs_of_nonneg (Int.le_of_lt (E.mpr P))
  · rw [if_neg P,←h]
    have q : r≤0 := Int.le_of_not_gt (fun j=>P (E.mp j))
    have pos : 0≤ -r := by
      have H := Int.neg_le_neg q
      rw [Int.neg_zero] at H
      exact H
    have e := Int.eq_natAbs_of_nonneg pos
    rw [Int.natAbs_neg] at e
    exact (Int.neg_neg r).symm.trans (congrArg Int.neg e)

/-- The signed scalar is read directly from input degree and integer gcd;
the compiled factor list needs no recombination stock in its interface. -/
theorem exact {p : List Int} {B : Basis p}
    (h : MasonNormalizedBasis.compute p=some B) :
    B.l=1 ∧ B.r=signed p := by
  obtain ⟨l,r,n,D,E⟩ := MasonGaussActual.normalized_signed_content h
  have s := (last_exact _ _).mpr D
  unfold signed
  rw [s]
  exact ⟨l,fromSign r E⟩

structure Factorization (p : List Int) where
  rows : List (List Int)
  squarefree : ∀ a,a∈rows → StockSquarefree.Squarefree a
  pairwise : MasonNestedPairwise.Pairwise rows
  identity : ∀ k,coefficients p k=coefficients (scale (signed p) (powers 1 rows)) k

def package {p : List Int} (B : Basis p) (h : MasonNormalizedBasis.compute p=some B) :
    Factorization p := by
  have E := exact h
  refine ⟨B.rows,B.squarefree,B.pairwise,?_⟩
  intro k
  have c := B.coeff k
  rw [E.1,E.2,scale_coeff,Int.one_mul] at c
  exact c

def compute (p : List Int) : Option (Factorization p) :=
  match h : MasonNormalizedBasis.compute p with
  | none => none
  | some B => some (package B h)

theorem actual_rows {p : List Int} :
    (compute p).map (fun F=>F.rows)=(MasonNormalizedBasis.compute p).map (fun B=>B.rows) := by
  unfold compute
  split
  · rename_i e; exact (congrArg (fun u : Option (Basis p)=>u.map (fun B=>B.rows)) e).symm
  · rename_i B e; exact (congrArg (fun u : Option (Basis p)=>u.map (fun B=>B.rows)) e).symm

#print axioms exact
#print axioms package
#print axioms compute
#print axioms actual_rows
end CoefficientPole.MasonSignedContentReadout
