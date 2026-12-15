import MasonStripScale1405
set_option autoImplicit false
namespace CoefficientPole.MasonPrimitiveUnique
open ListDegree (coefficients)
open IntegerDegree (Degree)
open MasonStripScale (Rel same_degree flip)
open SignedOrderCore PairArithmetic
open IntegerVanishing (nonzero_factor)

def content (p : List Int) : List (Nat × Int) → Int
  | [] => 0
  | (k,w)::t => w*coefficients p k+content p t

/-- Finite, executable positive primitive normal form evidence.
    The input terms select actual coefficient indices and witness content 1. -/
structure Normal (p : List Int) where
  n : Nat
  degree : Degree (coefficients p) n
  lead : 0 < coefficients p n
  tight : p.length=n+1
  terms : List (Nat × Int)
  primitive : content p terms=1

private theorem content_rel {p q : List Int} (R : Rel p q) (w : List (Nat×Int)) :
    R.s*content p w=R.t*content q w := by
  induction w with
  | nil => rw [content,content,Int.mul_zero,Int.mul_zero]
  | cons e t ih =>
    obtain ⟨k,v⟩ := e
    change R.s*(v*coefficients p k+content p t)=R.t*(v*coefficients q k+content q t)
    rw [distribute,distribute,switch R.s v,switch R.t v,R.eq,ih]

private theorem cancel_right {x y a : Int} (nz : a≠0) (H : x*a=y*a) : x=y := by
  have h : (x-y)*a=0 := by rw [subTimes,H,Int.sub_eq_add_neg,inverse]
  have z := (nonzero_factor nz).mp h
  have e := congrArg (fun u : Int=>u+y) z
  change (x-y)+y=0+y at e
  rw [Int.sub_eq_add_neg,asc,comm (-y),inverse,Int.add_zero,comm 0,Int.add_zero] at e
  exact e

private theorem fromContent {p q : List Int} (R : Rel p q) (terms : List (Nat×Int))
    (P : content p terms=1) :
    ∀ k, coefficients q k=content q terms*coefficients p k := by
  have C := content_rel R terms
  rw [P,timesComm _ 1,Int.one_mul] at C
  intro k
  have h := R.eq k
  rw [C,slide,switch R.t (content q terms),timesComm R.t (coefficients p k),
    ←slide (content q terms),timesComm R.t (coefficients q k)] at h
  exact (cancel_right R.nt h).symm

private theorem factor_pos {x y m : Int} (X : 0<x) (Y : 0<y) (E : y=m*x) : 0<m := by
  by_cases h : 0<m
  · exact h
  · have le := SignedOrderCore.scale X (order h)
    rw [timesComm x m,Int.mul_zero,←E] at le
    exact False.elim (noLt le Y)

private theorem one_if_positive {m n : Int} (M : 0<m) (N : 0<n) (E : m*n=1) : m=1 := by
  obtain ⟨a,A⟩ := oneRep M
  obtain ⟨b,B⟩ := oneRep N
  rw [A,B] at E
  change Int.ofNat ((a+1)*(b+1))=Int.ofNat 1 at E
  have eq := Int.ofNat.inj E
  have h := Nat.mul_le_mul_left (a+1) (Nat.zero_lt_succ b)
  rw [Nat.mul_one,eq] at h
  have z : a=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)
  rw [A,z]
  rfl

theorem coefficients_unique {p q : List Int} (P : Normal p) (Q : Normal q) (R : Rel p q) :
    ∀ k, coefficients p k=coefficients q k := by
  let m := content q P.terms
  let n := content p Q.terms
  have forward := fromContent R P.terms P.primitive
  have backward := fromContent (flip R) Q.terms Q.primitive
  have k := same_degree R P.degree Q.degree
  have posQ : 0<coefficients q P.n := k.symm ▸ Q.lead
  have M := factor_pos P.lead posQ (forward P.n)
  have N := factor_pos posQ P.lead (backward P.n)
  have e : (m*n)*coefficients q P.n=1*coefficients q P.n := by
    rw [slide]
    change m*(n*coefficients q P.n)=1*coefficients q P.n
    rw [← backward P.n,← forward P.n,Int.one_mul]
  have one := one_if_positive M N (cancel_right Q.degree.2 (by rw [←k] at *; exact e))
  intro j
  exact ((forward j).trans ((congrArg (fun a=>a*coefficients p j) one).trans (Int.one_mul _))).symm

private theorem list_unique {p q : List Int} (l : p.length=q.length)
    (H : ∀ k,coefficients p k=coefficients q k) : p=q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons x xs => cases l
  | cons x xs ih =>
    cases q with
    | nil => cases l
    | cons y ys =>
      have e : x=y := H 0
      have z := ih (Nat.succ.inj l) (fun k=>H (k+1))
      rw [e,z]

theorem unique {p q : List Int} (P : Normal p) (Q : Normal q) (R : Rel p q) : p=q :=
  list_unique (P.tight.trans ((congrArg (·+1) (same_degree R P.degree Q.degree)).trans Q.tight.symm))
    (coefficients_unique P Q R)

#print axioms coefficients_unique
#print axioms unique
end CoefficientPole.MasonPrimitiveUnique
