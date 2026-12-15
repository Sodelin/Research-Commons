import MasonPolynomialPower1240
import MasonFactorBudget1145
set_option autoImplicit false
namespace CoefficientPole.FinitePolynomialPacking
open IntegerSynthetic (eval)
open IntegerRowArithmetic ListDegree
open PolynomialPowerWronskian
open GlobalWronskianRow (row)
open PairArithmetic SignedOrderCore
open IntegerHost (rules)
open IntegerVanishing (product_nonzero)

structure Divides (p f : List Int) where
  q : List Int
  exact : ∀ k, coefficients f k=coefficients (product p q) k

structure Bezout (p q : List Int) where
  u : List Int
  v : List Int
  exact : ∀ k, coefficients (plus (product p u) (product q v)) k=coefficients [1] k

theorem eval_identical (p q : List Int) (h : ∀ k, coefficients p k=coefficients q k) (x : Int) :
    eval x p=eval x q :=
  (IntegerCenter.center_head x p).symm.trans
    ((CenteredTruncation.center_congruence x p q h 0).trans (IntegerCenter.center_head x q))

private theorem one_eval (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem four_shuffle (p q u v : Int) : (p*q)*(u*v)=(p*u)*(q*v) := by
  rw [slide,slide,switch q u v]

def packPair {p q f : List Int} (b : Bezout p q) (l : Divides p f) (r : Divides q f) :
    Divides (product p q) f where
  q := plus (product b.u r.q) (product b.v l.q)
  exact := by
    apply eval_identifies
    intro x
    have L := (eval_identical _ _ l.exact x).trans (product_eval _ _ _)
    have R := (eval_identical _ _ r.exact x).trans (product_eval _ _ _)
    have B := (eval_identical _ _ b.exact x).trans (one_eval x)
    rw [plus_eval,product_eval,product_eval] at B
    rw [product_eval,product_eval,plus_eval,product_eval,product_eval,distribute]
    have f₁ : (eval x p*eval x q)*(eval x b.u*eval x r.q) =
        (eval x p*eval x b.u)*eval x f :=
      (four_shuffle _ _ _ _).trans (congrArg ((eval x p*eval x b.u)*·) R.symm)
    have f₂ : (eval x p*eval x q)*(eval x b.v*eval x l.q) =
        (eval x q*eval x b.v)*eval x f := by
      rw [timesComm (eval x p) (eval x q)]
      exact (four_shuffle _ _ _ _).trans (congrArg ((eval x q*eval x b.v)*·) L.symm)
    rw [f₁,f₂,←distributeLeft,B,Int.one_mul]

inductive Tree : List Int → Type where
  | leaf (p : List Int) : Tree p
  | fork {p q : List Int} : Tree p → Tree q → Bezout p q → Tree (product p q)

def Receipts {p : List Int} (tr : Tree p) (f : List Int) : Type :=
  match tr with
  | .leaf p => Divides p f
  | .fork l r _ => Receipts l f × Receipts r f

def pack {p f : List Int} (tr : Tree p) (h : Receipts tr f) : Divides p f :=
  match tr with
  | .leaf _ => h
  | .fork l r b => packPair b (pack l h.1) (pack r h.2)

def power_receipt (g p q : List Int) (n : Nat) :
    Divides (power g n) (row (timesPower g p (n+1)) q) :=
  ⟨wronskianQuotient g p q n,fun k=>(powerDivisor g p q n).exact k |>.trans (product_coeff _ _ _).symm⟩

theorem factor_le_budget {p f : List Int} (z : Divides p f) {i d : Nat}
    (fact : IntegerDegree.Degree (coefficients p) i)
    (whole : IntegerDegree.Bound (coefficients f) d)
    {k : Nat} (nz : coefficients f k≠0) : i≤d := by
  cases e : lastDegree z.q with
  | none =>
    have zero := last_spec z.q
    rw [e] at zero
    have zz : Vanish rules (coefficients z.q) (k+1) := fun j _=>zero j
    have out := (z.exact k).trans ((product_coeff _ _ _).trans (zeroR zz (coefficients p) k (Nat.lt_succ_self _)))
    exact False.elim (nz out)
  | some j =>
    have q := (last_exact z.q j).mp e
    have top : coefficients f (i+j)=coefficients p i*coefficients z.q j :=
      (z.exact _).trans ((product_coeff _ _ _).trans
        (Degree.top_mul (A:=rules) (p:=coefficients p) (q:=coefficients z.q) fact.1 q.1))
    have live := product_nonzero fact.2 q.2
    have le : i+j≤d := Nat.le_of_not_lt (fun u=>live (top.symm.trans (whole _ u)))
    exact Nat.le_trans (Nat.le_add_right _ _) le

theorem packed_budget {p f : List Int} (tr : Tree p) (cases : Receipts tr f)
    {i d : Nat} (fact : IntegerDegree.Degree (coefficients p) i)
    (whole : IntegerDegree.Bound (coefficients f) d) {k : Nat} (nz : coefficients f k≠0) :
    i≤d := factor_le_budget (pack tr cases) fact whole nz

#print axioms eval_identical
#print axioms packPair
#print axioms pack
#print axioms power_receipt
#print axioms factor_le_budget
#print axioms packed_budget
def TreeDegree {p : List Int} (tr : Tree p) : Nat → Prop :=
  match tr with
  | .leaf p => IntegerDegree.Degree (coefficients p)
  | .fork l r _ => fun n=>∃ i j, TreeDegree l i ∧ TreeDegree r j ∧ n=i+j

theorem product_degree {p q : List Int} {i j : Nat}
    (P : IntegerDegree.Degree (coefficients p) i) (Q : IntegerDegree.Degree (coefficients q) j) :
    IntegerDegree.Degree (coefficients (product p q)) (i+j) := by
  refine ⟨?_,?_⟩
  · intro k h
    exact (product_coeff p q k).trans (Degree.support_mul (A:=rules)
      (p:=coefficients p) (q:=coefficients q) P.1 Q.1 k h)
  · intro e
    exact product_nonzero P.2 Q.2
      ((Degree.top_mul (A:=rules) (p:=coefficients p) (q:=coefficients q) P.1 Q.1).symm.trans
        ((product_coeff p q (i+j)).symm.trans e))

theorem tree_degree {p : List Int} (tr : Tree p) (n : Nat) (h : TreeDegree tr n) :
    IntegerDegree.Degree (coefficients p) n := by
  induction tr generalizing n with
  | leaf p => exact h
  | fork l r _ il ir =>
    obtain ⟨i,j,hs,ht,e⟩ := h
    exact e.symm ▸ product_degree (il _ hs) (ir _ ht)

/-- The sum of individually certified exact degrees fits the global
    bound. Every packing witness remains an actual finite polynomial row. -/
theorem inventory_budget {p f : List Int} (tr : Tree p) (cases : Receipts tr f) {i d : Nat}
    (count : TreeDegree tr i) (cap : IntegerDegree.Bound (coefficients f) d)
    {k : Nat} (nz : coefficients f k≠0) : i≤d :=
  packed_budget tr cases (tree_degree tr i count) cap nz

#print axioms product_degree
#print axioms tree_degree
#print axioms inventory_budget
def transfer {p f g : List Int} (h : ∀ k, coefficients f k=coefficients g k)
    (z : Divides p f) : Divides p g :=
  ⟨z.q,fun k=>(h k).symm.trans (z.exact k)⟩

theorem linear_owner {a b c : List Int} (h : ∀ k, coefficients c k=coefficients a k+coefficients b k) (k : Nat) :
    coefficients (row c b) k=coefficients (row a b) k :=
  (GlobalWronskianRow.coefficient _ _ _).trans
    (((AdditiveWronskian.triple _ _ _ h k).2).trans (GlobalWronskianRow.coefficient _ _ _).symm)

def actual_left_receipt (g p a b : List Int) (n : Nat)
    (h : ∀ k,coefficients (timesPower g p (n+1)) k=coefficients a k) :
    Divides (power g n) (row a b) :=
  transfer (fun k=>(GlobalWronskianRow.coefficient _ _ _).trans
    ((AdditiveWronskian.respects _ _ _ _ h (fun _=>rfl) k).trans
      (GlobalWronskianRow.coefficient _ _ _).symm)) (power_receipt g p b n)

def actual_sum_receipt (g p a b c : List Int) (n : Nat)
    (sum : ∀ k, coefficients c k=coefficients a k+coefficients b k)
    (h : ∀ k,coefficients (timesPower g p (n+1)) k=coefficients c k) :
    Divides (power g n) (row a b) :=
  transfer (linear_owner sum) (actual_left_receipt g p c b n h)

#print axioms actual_left_receipt
#print axioms actual_sum_receipt
def actual_right_receipt (g p a b : List Int) (n : Nat)
    (h : ∀ k,coefficients (timesPower g p (n+1)) k=coefficients b k) :
    Divides (power g n) (row a b) := by
  let d := actual_left_receipt g p b a n h
  refine ⟨scale (-1) d.q,?_⟩
  apply eval_identifies
  intro x
  have coefficientFlip (k : Nat) :
      coefficients (row a b) k=coefficients (scale (-1) (row b a)) k := by
    rw [scale_coeff,GlobalWronskianRow.coefficient,GlobalWronskianRow.coefficient,
      timesComm (-1),timesNeg, timesComm _ 1,Int.one_mul]
    exact WronskianOwnerOrder.wronskian_flip _ _ _
  have w := eval_identical _ _ coefficientFlip x
  have e := eval_identical _ _ d.exact x
  rw [scale_eval] at w
  rw [product_eval] at e
  rw [product_eval,scale_eval,w,e,switch]

#print axioms actual_right_receipt
theorem wronskian_inventory_budget (a b p : List Int) (tr : Tree p)
    (material : Receipts tr (row a b)) {i j used : Nat}
    (A : IntegerDegree.Bound (coefficients a) (i+1))
    (B : IntegerDegree.Bound (coefficients b) (j+1))
    (count : TreeDegree tr used) {k : Nat} (nz : coefficients (row a b) k≠0) :
    used ≤ i+j+1 :=
  inventory_budget tr material count (GlobalWronskianBudget.cap_row A B) nz

#print axioms wronskian_inventory_budget
end CoefficientPole.FinitePolynomialPacking
