import MasonBasisRestock1445
set_option autoImplicit false
namespace CoefficientPole.MasonLeadTrim
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerDegree (Degree)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (scale_coeff)
open MasonStripScale (Rel)
open SignedOrderCore PairArithmetic

def trim : List Int → Nat → List Int
  | _,0 => []
  | [],_+1 => []
  | a::as,n+1 => a::trim as n

private theorem keep (p : List Int) (n k : Nat) (h : k<n) :
    coefficients (trim p n) k=coefficients p k := by
  induction p generalizing n k with
  | nil =>
    cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      cases k with
      | zero => rfl
      | succ k => exact ih n k (Nat.lt_of_succ_lt_succ h)

private theorem cut (p : List Int) (n k : Nat) (h : n≤k) :
    coefficients (trim p n) k=0 := by
  induction p generalizing n k with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases k with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h)
      | succ k => exact ih n k (Nat.le_of_succ_le_succ h)

private theorem length_ge {p : List Int} {n : Nat} (h : coefficients p n≠0) :
    n+1≤p.length := by
  induction p generalizing n with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
    cases n with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ n => exact Nat.succ_le_succ (ih h)

private theorem length_exact (p : List Int) (n : Nat) (h : n≤p.length) :
    (trim p n).length=n := by
  induction p generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (Nat.not_succ_le_zero _ h)
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (ih n (Nat.le_of_succ_le_succ h))

theorem trim_coeff {p : List Int} {n : Nat} (D : Degree (coefficients p) n) (k : Nat) :
    coefficients (trim p (n+1)) k=coefficients p k := by
  by_cases h : k<n+1
  · exact keep p (n+1) k h
  · exact (cut p (n+1) k (Nat.le_of_not_lt h)).trans
      (D.1 k (Nat.lt_of_succ_le (Nat.le_of_not_lt h))).symm

private theorem scale_length (a : Int) (p : List Int) :
    (IntegerRowArithmetic.scale a p).length=p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

structure Oriented (p : List Int) where
  q : List Int
  degree : Nat
  exact : Degree (coefficients q) degree
  leadingPositive : 0<coefficients q degree
  spelling : q.length=degree+1
  stocks : Rel p q

private theorem negative_lead (x : Int) (nz : x≠0) (nonpos : ¬0<x) : 0< -x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (nz rfl)
    | succ n => exact False.elim (nonpos (Int.ofNat_lt.mpr (Nat.zero_lt_succ n)))
  | negSucc n => exact Int.ofNat_lt.mpr (Nat.zero_lt_succ n)

def from_degree {p : List Int} {n : Nat} (D : Degree (coefficients p) n) : Oriented p := by
  let a := trim p (n+1)
  have hc := trim_coeff D
  have hl := length_exact p (n+1) (length_ge D.2)
  by_cases e : 0<coefficients p n
  · exact ⟨a,n,⟨fun k h=>(hc k).trans (D.1 k h),fun z=>D.2 ((hc n).symm.trans z)⟩,
      (hc n).symm ▸ e,hl,⟨1,1,by decide,by decide,fun k=>congrArg (1*·) (hc k).symm⟩⟩
  · let b := IntegerRowArithmetic.scale (-1) a
    have h (k : Nat) : coefficients b k = -(coefficients p k) := by
      rw [scale_coeff,hc,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul]
    have pos : 0< -(coefficients p n) := negative_lead _ D.2 e
    have dn : Degree (coefficients b) n :=
      ⟨fun k z => (h k).trans (by rw [D.1 k z,Int.neg_zero]),
       fun z => Int.ne_of_gt pos ((h n).symm.trans z)⟩
    exact ⟨b,n,dn,(h n).symm ▸ pos,(scale_length _ a).trans hl,
      ⟨-1,1,by decide,by decide,fun k=>(by rw [Int.one_mul,h,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul])⟩⟩

def orient {p : List Int} (hp : Live p) : Oriented p := by
  cases s : lastDegree p with
  | none =>
    have H : False := by
      obtain ⟨k,h⟩ := hp
      have z := last_spec p
      rw [s] at z
      exact h (z k)
    exact False.elim H
  | some n => exact from_degree ((last_exact _ _).mp s)

#print axioms trim_coeff
#print axioms orient
end CoefficientPole.MasonLeadTrim
