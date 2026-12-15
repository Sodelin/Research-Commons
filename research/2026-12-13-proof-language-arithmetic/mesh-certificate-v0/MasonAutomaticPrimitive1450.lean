import MasonBasisProperties1450
import MasonPrimitiveCheck1445
import MasonPolynomialContentTerms1450
set_option autoImplicit false
namespace CoefficientPole.MasonAutomaticPrimitive
open MasonBasisProperties (Compact)
open MasonPrimitiveUnique (Normal)
open StockPolynomialContent (terms terms_exact)
open MasonPrimitiveCheck (check completeness)
open MasonNestedPairwise (Each)

def normal {p : List Int} (R : Compact p) : Normal p :=
  ⟨R.degree,R.exact,R.lead,R.tight,terms p,(terms_exact p).trans (congrArg Int.ofNat R.primitive)⟩

structure Checked (p : List Int) where
  report : Normal p
  accepted : check p (terms p)=some report

def checked {p : List Int} (R : Compact p) : Checked p :=
  ⟨normal R,completeness (normal R)⟩

def all {ps : List (List Int)} (B : Each Compact ps) : Each Checked ps :=
  B.changePred checked

theorem actual_checks {p : List Int} {B : MasonRawMultiplicityBasis.Basis p}
    (h : MasonNormalizedBasis.compute p=some B) : Nonempty (Each Checked B.rows) :=
  (MasonBasisProperties.actual_compact h).elim (fun H=>⟨all H⟩)

theorem packet_unique {p q : List Int} (P : Compact p) (Q : Compact q)
    (r : MasonStripScale.Rel p q) : p=q :=
  MasonPrimitiveCheck.cross_stock_unique (checked P).accepted (checked Q).accepted r

#print axioms normal
#print axioms checked
#print axioms actual_checks
#print axioms packet_unique
end CoefficientPole.MasonAutomaticPrimitive
