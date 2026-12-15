import MasonCompositeMinimum1810
set_option autoImplicit false
namespace CoefficientPole.MasonActualCompositeMinimum
open MasonSparseRejectWitness (Shared produce)
open MasonNegativeInventory (roster entries)
open MasonMinimumReportedFactor (selected)
open MasonCompactRecode (coefficientsAlias)
open MasonActualCanonicalLcm (meet sameStock)
open MasonCommonFactorAlias (positiveMeet)
open MasonIntegralCanonicalGcd (meetPrimitive)
open MasonContentDivisibilities (product_content)
open MasonCanonicalGcd (actual_greatest)
open MasonGaussSigned (PosLead)
open MasonIntegralBoundary (Integral)
open ListDegree (coefficients last_exact)
open IntegerPseudoEuclid (Live)
open IntegerDegree (Degree)
open StockPolynomialContent (content)

theorem self_coeff {p : List Int} (P : Live p) (E : MasonSparseUnitGuard.test p p=false)
    (H : PosLead p) (C : content p=1) (k : Nat) :
    coefficients (produce P P E).row k=coefficients p k := by
  let T := MasonCompactDomain.verified P
  let S := product_content T.2 T.2
  let J := positiveMeet T.2 T.2
  have F := StockEuclideanTransfer.self p
  have R := sameStock S.meetLeft (actual_greatest T.2 T.2 F F) ⟨J.n,J.deg.2⟩ P
  exact MasonIntegralLcmAgreement.coefficient_unique J H ((meetPrimitive T.2 T.2).trans C.symm) R k

theorem inventory_transfer {p : List Int} (P : Live p) (E : MasonSparseUnitGuard.test p p=false)
    (H : PosLead p) (C : content p=1) (S : Shared p p) (K : ∀ k,coefficients S.row k=coefficients p k) :
    entries (produce P P E)=entries S :=
  MasonReportAlgebra.congr_entries (MasonStripScale.flip (coefficientsAlias
    (fun k=>(self_coeff P E H C k).trans (K k).symm))) (roster (produce P P E)).2 (roster S).2

private abbrev p : List Int := [0,-1,1]
private abbrev xrow : List Int := [0,1]
private theorem D : Degree (coefficients p) 2 := (last_exact _ _).mp rfl
private theorem P : Live p := ⟨2,D.2⟩
private theorem E : MasonSparseUnitGuard.test p p=false := by
  cases e : MasonSparseUnitGuard.test p p with
  | false => rfl
  | true =>
    have H := (MasonSparseUnitGuard.exact p p).mp e
    have fail := MasonCoprimeGuardClean.nonconstant_shared D (StockEuclideanTransfer.self p) (StockEuclideanTransfer.self p)
    exact False.elim (fail ((MasonCoprimeGuardClean.exact_guard _ _).mpr H.2.2))

private def S : Shared p p := ⟨p,2,by decide,D,StockEuclideanTransfer.self p,StockEuclideanTransfer.self p⟩

theorem actual_one_block : entries (produce P P E)=[(1,p)] :=
  (inventory_transfer P E ⟨2,D,by decide⟩ rfl S (fun _=>rfl)).trans MasonCompositeMinimum.one_block

private theorem selected_singleton {a b : List Int} (W : Shared a b)
    (f : StockSparseBasis.Entry) (E : entries W=[f]) : (selected W).block=f := by
  have m := (selected W).member
  rw [E] at m
  exact List.mem_singleton.mp m

theorem actual_obstruction :
    (selected (produce P P E)).block=(1,p) ∧ (selected (produce P P E)).index+1=2 ∧
    (Nonempty (Integral xrow p) ∧ Degree (coefficients xrow) 1) := by
  have H := selected_singleton (produce P P E) (1,p) actual_one_block
  have w := (selected (produce P P E)).degree_exact
  rw [H] at w
  exact ⟨H,Option.some.inj (((last_exact _ _).mpr w).symm.trans ((last_exact _ _).mpr D)),
    MasonCompositeMinimum.not_global_minimum.2.2.1,MasonCompositeMinimum.not_global_minimum.2.2.2.1⟩

#print axioms self_coeff
#print axioms inventory_transfer
#print axioms actual_obstruction
end CoefficientPole.MasonActualCompositeMinimum
