import MasonActualCanonicalLcm1645
set_option autoImplicit false
namespace CoefficientPole.MasonEuclideanOptimum
open IntegerPseudoEuclid (Live combine combine_live)
open StockPolynomialPacking (Divides stock_degree_budget)
open MasonStripScale (Rel flip move)
open MasonActualLayers (moveDivisor)
open ListDegree (coefficients lastDegree last_exact)
open IntegerDegree (Degree)
open IntegerRowArithmetic (scale scale_coeff scale_eval eval_identifies)
open IntegerSynthetic (eval)

abbrev gcd (p q : List Int) := (combine p q).row
abbrev scan (p : List Int) := lastDegree p

def alignsEqual {a b : List Int} {i : Nat} (D : Divides a b)
    (A : Degree (coefficients a) i) (B : Degree (coefficients b) i) : Rel a b := by
  have H := StockScalarProportionality.same_degree_scalar D A B
  refine ⟨coefficients D.q 0,D.stock,H.1,D.live,?_⟩
  intro k
  have E := eval_identifies (scale D.stock b) (scale (coefficients D.q 0) a)
    (fun x=>by rw [scale_eval,scale_eval,H.2 x]) k
  exact (scale_coeff _ _ _).symm.trans (E.symm.trans (scale_coeff _ _ _))

def takes (g p : List Int) : Bool :=
  match scan g, scan (gcd g p) with
  | some i,some j => decide (i=j)
  | _,_ => false

theorem takes_reads {g p : List Int} (H : takes g p=true) :
    (∃ i,scan g=some i) ∧ scan g=scan (gcd g p) := by
  unfold takes at H
  split at H
  · rename_i i j A B
    exact ⟨⟨i,A⟩,A.trans ((congrArg some (of_decide_eq_true H)).trans B.symm)⟩
  · exact False.elim (Bool.noConfusion H)

def takesReceipt {g p : List Int} (H : takes g p=true) : Divides g p := by
  cases D : scan g with
  | none =>
    exact False.elim (by
      obtain ⟨⟨i,E⟩,_⟩ := takes_reads H
      exact Option.noConfusion (D.symm.trans E))
  | some i =>
    have E : scan (gcd g p)=some i := (takes_reads H).2.symm.trans D
    let T := ActualStockGcd.common_receipts g p
    let S := alignsEqual T.1 ((last_exact _ _).mp E) ((last_exact _ _).mp D)
    exact moveDivisor S T.2

theorem takes_complete {g p : List Int} (L : Live g) (H : Divides g p) :
    takes g p=true := by
  let T := ActualStockGcd.common_receipts g p
  let G := StockQuotientDegree.recover T.1 L
  let M := ActualStockGcd.greatest_receipt (StockEuclideanTransfer.self g) H
  have K := stock_degree_budget M G.sourceExact G.divisorExact.1 G.divisorExact.2
  have E : G.source=G.divisor := Nat.le_antisymm K
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq G.split.symm))
  unfold takes scan gcd
  rw [(last_exact _ _).mpr G.sourceExact,(last_exact _ _).mpr G.divisorExact]
  exact decide_eq_true E

theorem takes_iff {g p : List Int} (L : Live g) : takes g p=true ↔ Nonempty (Divides g p) :=
  ⟨fun H=>⟨takesReceipt H⟩,fun ⟨H⟩=>takes_complete L H⟩

private theorem both {a b : Bool} : (a&&b)=true ↔ a=true ∧ b=true := by
  cases a with
  | true => exact ⟨fun H=>⟨rfl,H⟩,fun H=>H.2⟩
  | false => exact ⟨fun H=>False.elim (Bool.noConfusion H),fun H=>False.elim (Bool.noConfusion H.1)⟩

def test (g p q : List Int) : Bool :=
  (takes g p && takes g q) && decide (scan g=scan (gcd p q))

theorem passes {g p q : List Int} (H : test g p q=true) :
    takes g p=true ∧ takes g q=true ∧ scan g=scan (gcd p q) := by
  unfold test at H
  obtain ⟨X,Y⟩ := both.mp H
  obtain ⟨A,B⟩ := both.mp X
  exact ⟨A,B,of_decide_eq_true Y⟩

structure Optimum (g p q : List Int) where
  left : Divides g p
  right : Divides g q
  live : Live g
  optimal : ∀ {d : List Int}, Divides d p → Divides d q → Divides d g
  alignment : Rel g (gcd p q)

def receipt {g p q : List Int} (H : test g p q=true) : Optimum g p q := by
  have E := passes H
  let P := takesReceipt E.1
  let Q := takesReceipt E.2.1
  let G := ActualStockGcd.greatest_receipt P Q
  cases F : scan g with
  | none =>
    exact False.elim (by
      obtain ⟨⟨i,I⟩,_⟩ := takes_reads E.1
      exact Option.noConfusion (F.symm.trans I))
  | some i =>
    let A := (last_exact _ _).mp F
    let B := (last_exact _ _).mp (E.2.2.symm.trans F)
    let T := alignsEqual G A B
    exact ⟨P,Q,⟨i,A.2⟩,fun U V=>move (flip T) (ActualStockGcd.greatest_receipt U V),T⟩

theorem complete {g p q : List Int} (L : Live g) (P : Divides g p) (Q : Divides g q)
    (H : ∀ {d : List Int},Divides d p → Divides d q → Divides d g) :
    test g p q=true := by
  let K := ActualStockGcd.greatest_receipt P Q
  let R := ActualStockGcd.common_receipts p q
  let E := StockQuotientDegree.recover (H R.1 R.2) L
  have S := stock_degree_budget K E.sourceExact E.divisorExact.1 E.divisorExact.2
  have D : E.source=E.divisor := Nat.le_antisymm S
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq E.split.symm))
  have e := ((last_exact _ _).mpr E.sourceExact).trans
    ((congrArg some D).trans ((last_exact _ _).mpr E.divisorExact).symm)
  exact both.mpr ⟨both.mpr ⟨takes_complete L P,takes_complete L Q⟩,decide_eq_true e⟩

theorem exact {g p q : List Int} : test g p q=true ↔ Nonempty (Optimum g p q) :=
  ⟨fun H=>⟨receipt H⟩,fun ⟨H⟩=>complete H.live H.left H.right H.optimal⟩

#print axioms takesReceipt
#print axioms takes_iff
#print axioms receipt
#print axioms exact
end CoefficientPole.MasonEuclideanOptimum
