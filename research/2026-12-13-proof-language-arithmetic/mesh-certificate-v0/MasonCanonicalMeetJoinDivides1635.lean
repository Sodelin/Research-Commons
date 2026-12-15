import MasonActualMeetJoin1630
import MasonTraceDivisibility1630
set_option autoImplicit false
namespace CoefficientPole.MasonCanonicalMeetJoinDivides
open MasonOuterWeights MasonOverlapMeetJoin MasonOverlapCanonical
open MasonOverlapSideViews (L R)
open MasonSingleAcrossRoster (Row Good)
open MasonNestedPairwise (Each Pairwise)
open MasonWeightedDivisibility (powered difference difference_eval)
open StockSparseBasis (Entry taggedProduct)
open ListDegree (coefficients)
open IntegerRowArithmetic (product product_eval scale_eval eval_identifies)
open IntegerSynthetic (eval)

theorem order {F G : Nat→Nat→Nat} (H : ∀ a b, F a b ≤ G a b)
    {rs : List Row} (P : Exponents rs) :
    MasonWeightedDivisibility.Le (relabel F P) (relabel G P) :=
  match P with
  | .nil => .nil
  | .cons a b T => .cons (H a b) (order H T)

def exactDivides {rs : List Row} {A B : Weights rs} {a b : Row}
    (H : MasonWeightedDivisibility.Le A B)
    (EA : ∀ x, view A x=eval x a) (EB : ∀ x,view B x=eval x b) :
    StockPolynomialPacking.Divides a b :=
  ⟨1,by decide,powered (difference A B),by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval,←EA,←EB]
    exact difference_eval H x⟩

abbrev represented {a b : List Entry} (O : MasonActualMeetJoin.Reports a b) : Type :=
    StockPolynomialPacking.Divides (taggedProduct O.meetRows) (taggedProduct a) ×
    StockPolynomialPacking.Divides (taggedProduct O.meetRows) (taggedProduct b) ×
    StockPolynomialPacking.Divides (taggedProduct a) (taggedProduct O.joinRows) ×
    StockPolynomialPacking.Divides (taggedProduct b) (taggedProduct O.joinRows)

def witnesses (a b : List Entry) (A : Each Good (a.map Prod.snd)) (B : Each Good (b.map Prod.snd))
    (Pa : Pairwise (a.map Prod.snd)) (Pb : Pairwise (b.map Prod.snd)) :
    represented (MasonActualMeetJoin.compute a b A B Pa Pb) := by
  let T := MasonOuterOverlap.compile A B Pa Pb
  let P := pairs T.trace (fromEntries a) (fromEntries b)
  let M := meet P
  let J := join P
  have Eleft (x : Int) : view (relabel L P) x=eval x (taggedProduct a) := by
    have H := MasonOverlapSideViews.left T.trace (fromEntries a) (fromEntries b) x
    change view (relabel L P) x=eval x (taggedProduct (entries (fromEntries a))) at H
    rw [from_entries] at H
    exact H
  have Eright (x : Int) : view (relabel R P) x=eval x (taggedProduct b) := by
    have H := MasonOverlapSideViews.right T.trace (fromEntries a) (fromEntries b) x
    change view (relabel R P) x=eval x (taggedProduct (entries (fromEntries b))) at H
    rw [from_entries] at H
    exact H
  have Em (x : Int) : view M x=eval x (taggedProduct (canon (entries M))) :=
    (canonical_eval _ ((rows_exact M).symm ▸ T.good) ((rows_exact M).symm ▸ T.separated) x).symm
  have Ej (x : Int) : view J x=eval x (taggedProduct (canon (entries J))) :=
    (canonical_eval _ ((rows_exact J).symm ▸ T.good) ((rows_exact J).symm ▸ T.separated) x).symm
  exact ⟨exactDivides (order Nat.min_le_left P) Em Eleft,
    exactDivides (order Nat.min_le_right P) Em Eright,
    exactDivides (order Nat.le_max_left P) Eleft Ej,
    exactDivides (order Nat.le_max_right P) Eright Ej⟩

theorem stocks_one (a b : List Entry) (A : Each Good (a.map Prod.snd)) (B : Each Good (b.map Prod.snd))
    (Pa : Pairwise (a.map Prod.snd)) (Pb : Pairwise (b.map Prod.snd)) :
    let W := witnesses a b A B Pa Pb
    W.1.stock=1 ∧ W.2.1.stock=1 ∧ W.2.2.1.stock=1 ∧ W.2.2.2.stock=1 :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms order
#print axioms exactDivides
#print axioms witnesses
#print axioms stocks_one
end CoefficientPole.MasonCanonicalMeetJoinDivides
