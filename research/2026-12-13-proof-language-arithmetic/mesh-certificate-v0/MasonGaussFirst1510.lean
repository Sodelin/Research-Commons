import MasonGaussLeading1505
import Init.Data.Int.DivMod.Lemmas
set_option autoImplicit false
namespace CoefficientPole.MasonGaussFirst
open ListDegree (coefficients)
open StockGaussLeading (Multiple)
open PairArithmetic SignedOrderCore

abbrev Stock (m a : Int) := {q : Int // a=m*q}

structure First (m : Int) (p : List Int) where
  index : Nat
  bound : index<p.length
  before : ∀ k,k<index → Stock m (coefficients p k)
  active : ¬ Multiple m (coefficients p index)

inductive Scan (m : Int) (p : List Int) : Type where
  | complete (all : ∀ k,Stock m (coefficients p k))
  | first (w : First m p)

/-- Scan only stored coefficients. The all-divisible branch also covers
    semantic padding beyond the list, with the literal zero quotient. -/
def scan (m : Int) : (p : List Int) → Scan m p
  | [] => .complete (fun _=>⟨0,(Int.mul_zero _).symm⟩)
  | x::xs =>
    if d : x%m=0 then
      let q : Stock m x := ⟨x/m,((timesComm m (x/m)).trans
        (Int.ediv_mul_cancel_of_dvd (Int.dvd_of_emod_eq_zero d))).symm⟩
      match scan m xs with
      | .complete T => .complete (fun k=>match k with | 0=>q | k+1=>T k)
      | .first H => .first
        ⟨H.index+1,Nat.succ_lt_succ H.bound,
          (fun k h=>match k with | 0=>q | k+1=>H.before k (Nat.lt_of_succ_lt_succ h)),
          H.active⟩
    else .first ⟨0,Nat.zero_lt_succ _,fun k h=>False.elim (Nat.not_lt_zero k h),
      fun H=>d (Int.emod_eq_zero_of_dvd H)⟩
termination_by structural p => p

private def weightedStock {m : Int} {p : List Int}
    (all : ∀ k,Stock m (coefficients p k)) (t : List (Nat×Int)) :
    Stock m (MasonPrimitiveUnique.content p t) :=
  match t with
  | [] => ⟨0,(Int.mul_zero _).symm⟩
  | (k,w)::t =>
    let a := all k
    let r := weightedStock all t
    ⟨w*a.1+r.1,by
      change w*coefficients p k+MasonPrimitiveUnique.content p t=m*(w*a.1+r.1)
      calc
        _ = w*(m*a.1)+m*r.1 := (congrArg (fun u=>w*u+MasonPrimitiveUnique.content p t) a.2).trans
          (congrArg (fun u=>w*(m*a.1)+u) r.2)
        _ = _ := by rw [switch w m,←distribute]⟩

def usingTerms (m : Int) (hm : 1<m) {p : List Int} (ts : List (Nat×Int))
    (e : MasonPrimitiveUnique.content p ts = 1) : First m p :=
  match scan m p with
  | .first H => H
  | .complete A => False.elim (by
    let W := weightedStock A ts
    have dv : Multiple m 1 := ⟨W.1,e.symm.trans W.2⟩
    have z := Int.emod_eq_zero_of_dvd dv
    rw [Int.emod_eq_of_lt (by decide : (0:Int)≤1) hm] at z
    exact (by decide : (1:Int)≠0) z)

def primitive (m : Int) (hm : 1<m) {p : List Int}
    (h : StockPolynomialContent.content p=1) : First m p :=
  usingTerms m hm (StockPolynomialContent.terms p)
    ((StockPolynomialContent.terms_exact p).trans (congrArg Int.ofNat h))

def First.earlier {m : Int} {p : List Int} (f : First m p) :
    ∀ k,k<f.index → Multiple m (coefficients p k) :=
  fun k h=>⟨(f.before k h).1,(f.before k h).2⟩

theorem index_fixture : (primitive 2 (by decide) (p:=[4,0,-3]) (by decide)).index=2 := by rfl

#print axioms scan
#print axioms usingTerms
#print axioms primitive
#print axioms First.earlier
#print axioms index_fixture
end CoefficientPole.MasonGaussFirst
