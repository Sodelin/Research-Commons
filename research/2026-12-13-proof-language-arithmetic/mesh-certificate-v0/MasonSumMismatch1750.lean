import MasonCertificateCheck1300
set_option autoImplicit false
namespace CoefficientPole.MasonSumMismatch
open ListDegree (coefficients)
open MasonCertificateCheck (allZero sameRows)

structure First (p q : List Int) where
  index : Nat
  different : coefficients p index≠coefficients q index
  prior : ∀ k,k<index → coefficients p k=coefficients q k

private theorem zeroHead (p q : List Int) {a b : Int} (H : a≠b) :
    coefficients (a::p) 0≠coefficients (b::q) 0 := H

private def prependSame {p q : List Int} {a b : Int} (H : a=b) (R : First p q) :
    First (a::p) (b::q) :=
  ⟨R.index+1,R.different,fun k h=>match k with
    | 0 => H
    | j+1 => R.prior j (Nat.lt_of_succ_lt_succ h)⟩

def flip {p q : List Int} (H : First p q) : First q p :=
  ⟨H.index,fun h=>H.different h.symm,fun k hk=>(H.prior k hk).symm⟩

private def firstZero : (p : List Int) → allZero p=false → First p []
  | [],E => False.elim (Bool.noConfusion E)
  | a::ps,E =>
    if h : a=0 then
      let H : allZero ps=false := by
        change (decide (a=0) && allZero ps)=false at E
        rw [decide_eq_true h] at E
        exact E
      let T := firstZero ps H
      ⟨T.index+1,T.different,fun k b=>match k with
        | 0 => h
        | j+1 => T.prior j (Nat.lt_of_succ_lt_succ b)⟩
    else
      ⟨0,h,fun k z=>False.elim (Nat.not_lt_zero k z)⟩

def first : (p q : List Int) → sameRows p q=false → First p q
  | [],q,E => flip (firstZero q E)
  | a::p,[],E => firstZero (a::p) E
  | a::p,b::q,E =>
    if h : a=b then
      let Z : sameRows p q=false := by
        change (decide (a=b) && sameRows p q)=false at E
        rw [decide_eq_true h] at E
        exact E
      prependSame h (first p q Z)
    else
      ⟨0,zeroHead p q h,fun k z=>False.elim (Nat.not_lt_zero k z)⟩

#print axioms first
end CoefficientPole.MasonSumMismatch
