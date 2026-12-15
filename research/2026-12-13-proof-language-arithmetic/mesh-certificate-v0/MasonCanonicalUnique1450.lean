import MasonNormalizedBasis1445
set_option autoImplicit false
namespace CoefficientPole.MasonCanonicalUnique
open MasonNormalizedBasis (CanonicalRow canonicalRow)
open MasonStripScale (Rel same_degree flip)
open MasonStripRunScale (trans)
open ListDegree (coefficients)
open IntegerRowArithmetic (scale scale_coeff)
open StockPolynomialContent (content)
open SignedOrderCore PairArithmetic
open IntegerVanishing (nonzero_factor)

private theorem absContentScale (s : Int) (p : List Int) :
    content (scale s p)=s.natAbs*content p := by
  induction p with
  | nil => exact (Nat.mul_zero _).symm
  | cons x xs ih =>
    change Nat.gcd (s*x).natAbs (content (scale s xs))=_
    rw [Int.natAbs_mul,ih]
    exact Nat.gcd_mul_left _ _ _

private theorem contentAlias {p q : List Int} (H : ∀ k,coefficients p k=coefficients q k) :
    content p=content q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons x xs ih =>
      have e : x=0 := (H 0).symm
      change 0=Nat.gcd x.natAbs (content xs)
      rw [e]
      change 0=Nat.gcd 0 (content xs)
      rw [Nat.gcd_zero_left]
      exact ih (fun k=>H (k+1))
  | cons x xs ih =>
    cases q with
    | nil =>
      have e : x=0 := H 0
      change Nat.gcd x.natAbs (content xs)=0
      rw [e]
      change Nat.gcd 0 (content xs)=0
      rw [Nat.gcd_zero_left]
      exact ih (q:=[]) (fun k=>H (k+1))
    | cons y ys =>
      have e : x=y := H 0
      change Nat.gcd x.natAbs (content xs)=Nat.gcd y.natAbs (content ys)
      rw [e,ih (fun k=>H (k+1))]

private theorem equalAbs {p q : List Int} (P : content p=1) (Q : content q=1) (H : Rel p q) :
    H.s.natAbs=H.t.natAbs := by
  have e := contentAlias (p:=scale H.s p) (q:=scale H.t q)
    (fun k=>(scale_coeff _ _ _).trans ((H.eq k).trans (scale_coeff _ _ _).symm))
  rw [absContentScale,absContentScale,P,Q,Nat.mul_one,Nat.mul_one] at e
  exact e

private theorem same_scalar {s t x y : Int} (ns : s≠0) (nt : t≠0)
    (xPos : 0<x) (yPos : 0<y) (h : s*x=t*y) (e : s.natAbs=t.natAbs) : s=t := by
  cases s with
  | ofNat a =>
    cases t with
    | ofNat b =>
      exact congrArg Int.ofNat e
    | negSucc b =>
      have p : 0<Int.ofNat a := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero (fun z=>ns (congrArg Int.ofNat z)))
      have plus : 0<Int.ofNat a*x := Int.mul_pos p xPos
      have mn : Int.negSucc b≤0 := Int.negSucc_le_zero b
      have neg := SignedOrderCore.scale yPos mn
      rw [Int.mul_zero,timesComm y] at neg
      exact False.elim (noLt neg (h ▸ plus))
  | negSucc a =>
    cases t with
    | ofNat b =>
      have p : 0<Int.ofNat b := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero (fun z=>nt (congrArg Int.ofNat z)))
      have plus : 0<Int.ofNat b*y := Int.mul_pos p yPos
      have mn : Int.negSucc a≤0 := Int.negSucc_le_zero a
      have neg := SignedOrderCore.scale xPos mn
      rw [Int.mul_zero,timesComm x] at neg
      exact False.elim (noLt neg (h.symm ▸ plus))
    | negSucc b =>
      exact congrArg Int.negSucc (Nat.succ.inj e)

private theorem cancel {s x y : Int} (n : s≠0) (e : s*x=s*y) : x=y := by
  have h : (x-y)*s=0 := by
    rw [subTimes,timesComm x s,timesComm y s,e,Int.sub_eq_add_neg,inverse]
  have z := (nonzero_factor n).mp h
  have c := congrArg (fun k : Int=>k+y) z
  change (x-y)+y=0+y at c
  rw [Int.sub_eq_add_neg,asc,comm (-y),inverse,Int.add_zero,comm 0,Int.add_zero] at c
  exact c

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

theorem unique {p q : List Int} (P : CanonicalRow p) (Q : CanonicalRow q)
    (r : Rel P.row Q.row) : P.row=Q.row := by
  have i := same_degree r P.degree Q.degree
  have y : 0<coefficients Q.row P.index := i.symm ▸ Q.positive
  have s := same_scalar r.ns r.nt P.positive y (r.eq P.index)
    (equalAbs P.primitiveContent Q.primitiveContent r)
  refine list_unique (P.tight.trans ((congrArg (·+1) i).trans Q.tight.symm)) (fun k=>?_ )
  exact cancel r.ns ((r.eq k).trans (congrArg (· * coefficients Q.row k) s.symm))

theorem computed_unique {p q : List Int} (P : IntegerPseudoEuclid.Live p) (Q : IntegerPseudoEuclid.Live q)
    (r : Rel p q) : (canonicalRow p P).row=(canonicalRow q Q).row :=
  unique (canonicalRow p P) (canonicalRow q Q)
    (trans (flip (canonicalRow p P).related) (trans r (canonicalRow q Q).related))

#print axioms unique
#print axioms computed_unique
end CoefficientPole.MasonCanonicalUnique
