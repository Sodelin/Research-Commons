import MasonDisjointProduct1555
import MasonIndependentCanonicalClient1530
set_option autoImplicit false
namespace CoefficientPole.MasonDisjointCanonical
open IntegerRowArithmetic (product plus scale)
open MasonBasisProperties (Compact)
open MasonNestedPairwise (Each)
open MasonDisjointProduct (Row Zip Cross combine)
open MasonRawMultiplicityBasis (Basis)
open StockSparseBasis (compact)
open ListDegree (coefficients)

private theorem scale_len (z : Int) (p : Row) : (scale z p).length=p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

private theorem plus_len (p q : Row) : (plus p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons x xs => exact (Nat.max_eq_right (Nat.zero_le _)).symm
  | cons x xs ih =>
    cases q with
    | nil => exact (Nat.max_eq_left (Nat.zero_le _)).symm
    | cons y ys =>
      change (plus xs ys).length+1=max (xs.length+1) (ys.length+1)
      rw [ih]
      exact (Nat.succ_max_succ _ _).symm

private theorem product_len (x : Int) (a b : Row) (h : 0<b.length) :
    (product (x::a) b).length=a.length+b.length := by
  induction a generalizing x with
  | nil =>
    change (plus (scale x b) [0]).length=0+b.length
    rw [plus_len,scale_len,Nat.zero_add]
    exact Nat.max_eq_left h
  | cons y ys ih =>
    change (plus (scale x b) (0::product (y::ys) b)).length=(ys.length+1)+b.length
    rw [plus_len,scale_len]
    change max b.length ((product (y::ys) b).length+1)=(ys.length+1)+b.length
    rw [ih y,Nat.succ_add]
    exact Nat.max_eq_right (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))

def compact_product {p q : Row} (P : Compact p) (Q : Compact q) : Compact (product p q) := by
  let L := MasonGaussSigned.multiply ⟨P.degree,P.exact,P.lead⟩ ⟨Q.degree,Q.exact,Q.lead⟩
  refine ⟨L.n,L.deg,?_,L.lead,MasonGaussActual.primitive_product P.primitive Q.primitive⟩
  have qp : 0<q.length := Q.tight.symm ▸ Nat.zero_lt_succ Q.degree
  cases p with
  | nil => exact False.elim (Nat.noConfusion P.tight)
  | cons x xs =>
    have e := Nat.succ.inj P.tight
    change (product (x::xs) q).length = (P.degree+Q.degree)+1
    rw [product_len x xs q qp,e,Q.tight,Nat.add_succ]

def each {a b c : List Row} (Z : Zip a b c)
    (A : Each Compact a) (B : Each Compact b) : Each Compact c :=
  match Z,A,B with
  | .nil,_,_ => .nil
  | .cons T,.cons p A,.cons q B => .cons (compact_product p q) (each T A B)

theorem actual_product {p q : Row} (A : Basis p) (B : Basis q) {c : List Row}
    (Z : Zip A.rows B.rows c) (X : Cross A.rows B.rows)
    (SA : Each Compact A.rows) (SB : Each Compact B.rows) :
    ∃ O : MasonCompactReport.Output (product p q),
       MasonCompactReport.compute (product p q)=some O ∧ O.entries=compact 1 c :=
  MasonIndependentCanonicalClient.actual_unique (combine A B Z X) (each Z SA SB)

theorem exact_signed_product {p q : Row} {A : Basis p} {B : Basis q} {c : List Row}
    (a : MasonNormalizedBasis.compute p=some A) (b : MasonNormalizedBasis.compute q=some B)
    (Z : Zip A.rows B.rows c) (X : Cross A.rows B.rows)
    (SA : Each Compact A.rows) (SB : Each Compact B.rows) :
    MasonSignedContentReadout.signed (product p q) =
      MasonSignedContentReadout.signed p * MasonSignedContentReadout.signed q := by
  let D := combine A B Z X
  have l : D.l=1 := by
    change A.l*B.l=1
    rw [(MasonSignedContentReadout.exact a).1,(MasonSignedContentReadout.exact b).1]
    rfl
  have r : D.r=MasonSignedContentReadout.signed p*MasonSignedContentReadout.signed q := by
    change A.r*B.r=_
    rw [(MasonSignedContentReadout.exact a).2,(MasonSignedContentReadout.exact b).2]
  have e : MasonStockRatioReduce.content D.l D.r=1 := by
    unfold MasonStockRatioReduce.content
    rw [l]
    exact Nat.gcd_one_left _
  have t : (MasonIndependentCanonicalClient.stocks D).r=D.r := by
    unfold MasonIndependentCanonicalClient.stocks MasonStockRatioReduce.reduce
    change (MasonNormalizedBasis.positiveStocks (MasonStockRatioReduce.cancelStock _ _ _ _ _)).r=_
    unfold MasonNormalizedBasis.positiveStocks
    split
    · rename_i neg
      have v : D.l / Int.ofNat (MasonStockRatioReduce.content D.l D.r) <0 := neg
      rw [e] at v
      change D.l/1<0 at v
      rw [l,Int.ediv_one] at v
      exact False.elim ((by decide : ¬ (1:Int)<0) v)
    · change D.r / Int.ofNat (MasonStockRatioReduce.content D.l D.r)=D.r
      rw [e]
      exact Int.ediv_one _
  exact (MasonIndependentCanonicalClient.stock_readout D (each Z SA SB)).2.1.symm.trans (t.trans r)

#print axioms compact_product
#print axioms each
#print axioms actual_product
#print axioms exact_signed_product
end CoefficientPole.MasonDisjointCanonical
