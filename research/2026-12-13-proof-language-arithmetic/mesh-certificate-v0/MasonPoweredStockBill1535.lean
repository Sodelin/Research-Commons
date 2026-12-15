import MasonNormalizedBasis1445
set_option autoImplicit false
namespace CoefficientPole.MasonPoweredStockBill
open MasonBasisRestock (Rows weightedRel restock chooseRows normalize)
open MasonRawMultiplicityBasis (Basis powers)
abbrev Row := List Int
open IntegerRowArithmetic (scale)
open MasonNormalizedBasis (canonicalStocks)
open ListDegree (coefficients)
open PairArithmetic SignedOrderCore

def prices {a b : List Row} : Rows a b → List (Int×Int)
  | .nil => []
  | .cons r t => (r.s,r.t)::prices t

/-- Absolute slot numbering is part of the stock bill: a stock at slot k
    contributes its k-th power, including even-power cancellation of sign. -/
def bill (n : Nat) : List (Int×Int) → Int×Int
  | [] => (1,1)
  | (s,t)::tail =>
    let p := bill (n+1) tail
    (s^n*p.1,t^n*p.2)

def append {a b c d : List Row} (R : Rows a b) (S : Rows c d) :
    Rows (a++c) (b++d) :=
  match R with
  | .nil => S
  | .cons r t => .cons r (append t S)

theorem prices_append {a b c d : List Row} (R : Rows a b) (S : Rows c d) :
    prices (append R S)=prices R++prices S := by
  induction R with
  | nil => rfl
  | cons r t ih => exact congrArg ((r.s,r.t)::·) ih

theorem prices_length {a b : List Row} (R : Rows a b) : (prices R).length=a.length := by
  induction R with
  | nil => rfl
  | cons r t ih => exact congrArg Nat.succ ih

theorem weighted_exact {a b : List Row} (R : Rows a b) (n : Nat) :
    ((weightedRel R n).s,(weightedRel R n).t)=bill n (prices R) := by
  induction R generalizing n with
  | nil => rfl
  | cons r t ih =>
    exact congrArg (fun p : Int×Int => (r.s^n*p.1,r.t^n*p.2)) (ih (n+1))

theorem bill_append (n : Nat) (A B : List (Int×Int)) :
    bill n (A++B)=((bill n A).1*(bill (n+A.length) B).1,
      (bill n A).2*(bill (n+A.length) B).2) := by
  induction A generalizing n with
  | nil =>
    change bill n B = (1*(bill (n+0) B).1,1*(bill (n+0) B).2)
    rw [Nat.add_zero,Int.one_mul,Int.one_mul]
  | cons a A ih =>
    obtain ⟨s,t⟩ := a
    change (s^n*(bill (n+1) (A++B)).1,t^n*(bill (n+1) (A++B)).2) =
      ((s^n*(bill (n+1) A).1)*(bill (n+(A.length+1)) B).1,
        (t^n*(bill (n+1) A).2)*(bill (n+(A.length+1)) B).2)
    have e : (n+1)+A.length=n+(A.length+1) :=
      (Nat.succ_add n A.length).trans (Nat.add_succ n A.length).symm
    rw [ih (n+1),e,slide (s^n),slide (t^n)]

theorem append_exact {a b c d : List Row} (R : Rows a b) (S : Rows c d) (n : Nat) :
    ((weightedRel (append R S) n).s,(weightedRel (append R S) n).t)=
      ((weightedRel R n).s*(weightedRel S (n+a.length)).s,
       (weightedRel R n).t*(weightedRel S (n+a.length)).t) := by
  rw [weighted_exact,prices_append,bill_append,prices_length]
  exact congrArg₂' (fun (a b : Int×Int)=>(a.1*b.1,a.2*b.2))
    (weighted_exact R n).symm (weighted_exact S (n+a.length)).symm
where
  congrArg₂' {a b c d : Int×Int} (f : Int×Int→Int×Int→Int×Int) (h : a=b) (j : c=d) :
      f a c=f b d := h ▸ j ▸ rfl

theorem restock_billed {p : Row} (B : Basis p) {rs : List Row} (R : Rows B.rows rs) :
    let w := bill 1 (prices R)
    (restock B R).l = B.l*w.1 ∧ (restock B R).r = B.r*w.2 ∧
    ∀ k,coefficients (scale (B.l*w.1) p) k=coefficients (scale (B.r*w.2) (powers 1 rs)) k := by
  intro w
  have f := congrArg Prod.fst (weighted_exact R 1)
  have g := congrArg Prod.snd (weighted_exact R 1)
  have s : (restock B R).l=B.l*w.1 := congrArg (B.l*·) f
  have t : (restock B R).r=B.r*w.2 := congrArg (B.r*·) g
  refine ⟨s,t,fun k=>?_⟩
  rw [←s,←t]
  exact (restock B R).coeff k

theorem actual_canonical_bill {p : Row} (B : Basis p) :
    let R := (chooseRows canonicalStocks B.rows B.squarefree).2
    let rs := (chooseRows canonicalStocks B.rows B.squarefree).1
    let w := bill 1 (prices R)
    (normalize canonicalStocks B).l=B.l*w.1 ∧ (normalize canonicalStocks B).r=B.r*w.2 ∧
    ∀ k,coefficients (scale (B.l*w.1) p) k=coefficients (scale (B.r*w.2) (powers 1 rs)) k :=
  restock_billed B (chooseRows canonicalStocks B.rows B.squarefree).2

theorem signed_fixture : bill 1 [(-2,1),(3,1),(-2,-1)]= (144,-1) := rfl

#print axioms weighted_exact
#print axioms append_exact
#print axioms restock_billed
#print axioms actual_canonical_bill
#print axioms signed_fixture
end CoefficientPole.MasonPoweredStockBill
