import MasonPoweredStockBill1535
import MasonStripRunScale1405
set_option autoImplicit false
namespace CoefficientPole.MasonRestockComposition
open MasonBasisRestock (Rows weightedRel restock)
open MasonRawMultiplicityBasis (Basis)
open MasonPoweredStockBill (prices bill)
open MasonStripRunScale (trans)
open PairArithmetic SignedOrderCore

def compose {a b c : List (List Int)} (R : Rows a b) (S : Rows b c) : Rows a c :=
  match R,S with
  | .nil,.nil => .nil
  | .cons r U,.cons s V => .cons (trans r s) (compose U V)

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem powMul (s t : Int) (n : Nat) : (s*t)^n=s^n*t^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ s,Int.pow_succ t,ih,grid]

theorem bill_compose {a b c : List (List Int)} (R : Rows a b) (S : Rows b c) (n : Nat) :
    bill n (prices (compose R S)) =
      ((bill n (prices R)).1*(bill n (prices S)).1,
       (bill n (prices R)).2*(bill n (prices S)).2) := by
  induction R generalizing c n with
  | nil => cases S; rfl
  | cons r U ih =>
    cases S with
    | cons s V =>
      change ((s.s*r.s)^n*(bill (n+1) (prices (compose U V))).1,
        (r.t*s.t)^n*(bill (n+1) (prices (compose U V))).2) =
      ((r.s^n*(bill (n+1) (prices U)).1)*(s.s^n*(bill (n+1) (prices V)).1),
       (r.t^n*(bill (n+1) (prices U)).2)*(s.t^n*(bill (n+1) (prices V)).2))
      rw [ih V (n+1),timesComm s.s r.s,powMul,powMul,grid (r.s^n) (s.s^n),grid (r.t^n) (s.t^n)]

theorem effective_stocks {a b c : List (List Int)} (R : Rows a b) (S : Rows b c) (n : Nat) :
    ((weightedRel (compose R S) n).s,(weightedRel (compose R S) n).t) =
      ((weightedRel R n).s*(weightedRel S n).s,(weightedRel R n).t*(weightedRel S n).t) := by
  have a := MasonPoweredStockBill.weighted_exact R n
  have b := MasonPoweredStockBill.weighted_exact S n
  rw [MasonPoweredStockBill.weighted_exact,bill_compose]
  exact (congrArg (fun k : Int×Int=>(k.1*(bill n (prices S)).1,k.2*(bill n (prices S)).2)) a.symm).trans
    (congrArg (fun k : Int×Int=>((weightedRel R n).s*k.1,(weightedRel R n).t*k.2)) b.symm)

/-- Stage grouping of a fixed exact row restock does not alter either
    computed pre-reduction recombination stock or the final coefficient rows. -/
theorem sequential {p : List Int} (A : Basis p) {b c : List (List Int)}
    (R : Rows A.rows b) (S : Rows b c) :
    let B := restock (restock A R) S
    let C := restock A (compose R S)
    B.rows=C.rows ∧ B.l=C.l ∧ B.r=C.r := by
  intro B C
  have J := effective_stocks R S 1
  refine ⟨rfl,?_,?_⟩
  · change (A.l*(weightedRel R 1).s)*(weightedRel S 1).s=
      A.l*(weightedRel (compose R S) 1).s
    have e : (weightedRel (compose R S) 1).s=(weightedRel R 1).s*(weightedRel S 1).s := congrArg Prod.fst J
    rw [e,slide]
  · change (A.r*(weightedRel R 1).t)*(weightedRel S 1).t=
      A.r*(weightedRel (compose R S) 1).t
    have e : (weightedRel (compose R S) 1).t=(weightedRel R 1).t*(weightedRel S 1).t := congrArg Prod.snd J
    rw [e,slide]

#print axioms compose
#print axioms bill_compose
#print axioms effective_stocks
#print axioms sequential
end CoefficientPole.MasonRestockComposition
