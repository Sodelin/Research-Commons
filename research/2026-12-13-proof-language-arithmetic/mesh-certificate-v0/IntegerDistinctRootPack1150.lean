import IntegerSyntheticFactor1150
import MasonIntegerCoefficients
set_option autoImplicit false
namespace CoefficientPole.IntegerSynthetic
open SignedOrderCore PairArithmetic

private theorem product_zero {a b : Int} (ne : a≠0) (e : a*b=0) : b=0 := by
  by_cases bz : b=0
  · exact bz
  by_cases p : 0<a
  · obtain ⟨m,h⟩ := oneRep p
    have z : IntegerHost.rules.eq (IntegerHost.rules.wt (m+1) b) (IntegerHost.rules.wt 0 b) := by
      change Int.ofNat (m+1)*b=0*b
      rw [←h,e,zeroTimes]
    exact False.elim (Nat.noConfusion (IntegerHost.rules.faithful bz z))
  by_cases q : a<0
  · have t := (gap a 0).mp q
    rw [Int.sub_eq_add_neg,comm 0,Int.add_zero] at t
    obtain ⟨m,h⟩ := oneRep t
    have z : IntegerHost.rules.eq (IntegerHost.rules.wt (m+1) b) (IntegerHost.rules.wt 0 b) := by
      change Int.ofNat (m+1)*b=0*b
      rw [←h,timesComm (-a) b,timesNeg,timesComm b a,e,Int.neg_zero,zeroTimes]
    exact False.elim (Nat.noConfusion (IntegerHost.rules.faithful bz z))
  exact False.elim (ne (anti (order p) (order q)))

theorem other_root (p : List Int) {r s : Int} (root : eval r p=0) (away : s≠r) :
    eval s p=0 ↔ eval s (divide r p).2=0 := by
  constructor
  · intro z
    have nz : s-r≠0 := by
      intro e
      have u := congrArg (fun t : Int=>t+r) e
      change (s-r)+r=0+r at u
      rw [Int.sub_eq_add_neg,asc,comm (-r) r,inverse,Int.add_zero,comm 0,Int.add_zero] at u
      exact away u
    exact product_zero nz ((factor_exact r p root s).symm.trans z)
  · intro z
    rw [factor_exact r p root,z,Int.mul_zero]

def quotientRow : List Int → List Int → List Int
  | [],p => p
  | r::rs,p => quotientRow rs (divide r p).2

def linearPack (x : Int) : List Int → Int
  | [] => 1
  | r::rs => (x-r)*linearPack x rs

theorem pack_exact (rs p : List Int) (d : List.Pairwise (fun a b : Int=>a≠b) rs)
    (roots : ∀ r, r∈rs → eval r p=0) (x : Int) :
    eval x p=linearPack x rs*eval x (quotientRow rs p) := by
  induction rs generalizing p with
  | nil => exact (Int.one_mul _).symm
  | cons r rs ih =>
    have h := roots r (List.mem_cons_self ..)
    obtain ⟨different,ds⟩ := List.pairwise_cons.mp d
    have remain : ∀ s, s∈rs → eval s (divide r p).2=0 := by
      intro s hs
      exact (other_root p h (fun z=>different s hs z.symm)).mp (roots s (List.mem_cons_of_mem _ hs))
    calc
      eval x p = (x-r)*eval x (divide r p).2 := factor_exact r p h x
      _ = (x-r)*(linearPack x rs*eval x (quotientRow rs (divide r p).2)) :=
        congrArg (fun w=>(x-r)*w) (ih _ ds remain)
      _ = _ := (slide _ _ _).symm

private theorem drop_length (n k : Nat) : (n-1)-k=n-(k+1) := by
  cases n with
  | zero => rw [Nat.zero_sub,Nat.zero_sub]
  | succ n => rw [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]

private theorem sub_nonpos {n k : Nat} (h : n≤k) : n-k=0 := by
  induction n generalizing k with
  | zero => exact Nat.zero_sub _
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero n h)
    | succ k => exact (Nat.succ_sub_succ_eq_sub n k).trans (ih (Nat.le_of_succ_le_succ h))

theorem quotient_length (rs p : List Int) :
    (quotientRow rs p).length=p.length-rs.length := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    change (quotientRow rs (divide r p).2).length=p.length-(rs.length+1)
    rw [ih,length_drop,drop_length]

/-- A nonzero evaluation prevents an empty quotient, so a complete
    distinct-root roster cannot reach the original coefficient count. -/
theorem root_count (rs p : List Int) (d : List.Pairwise (fun a b : Int=>a≠b) rs)
    (roots : ∀ r, r∈rs → eval r p=0) {y : Int} (nonzero : eval y p≠0) :
    rs.length<p.length := by
  apply Nat.lt_of_not_ge
  intro bad
  have h := quotient_length rs p
  rw [sub_nonpos bad] at h
  have Q := List.length_eq_zero_iff.mp h
  apply nonzero
  rw [pack_exact rs p d roots y,Q]
  exact Int.mul_zero _

private theorem eval_zero_row (p : List Int)
    (z : ∀ k,ListDegree.coefficients p k=0) (x : Int) : eval x p=0 := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    have h := ih (fun k=>z (k+1))
    have u := z 0
    change a=0 at u
    change a+x*eval x t=0
    rw [u,h,Int.mul_zero,Int.add_zero]

/-- Certified degree, rather than list length, controls evaluation;
    taking only the supported prefix does not change its value. -/
theorem eval_take (p : List Int) (d : Nat)
    (cap : IntegerDegree.Bound (ListDegree.coefficients p) d) (x : Int) :
    eval x (p.take (d+1))=eval x p := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons a t =>
      have e := eval_zero_row t (fun k=>cap (k+1) (Nat.zero_lt_succ _)) x
      change a+x*0=a+x*eval x t
      rw [e]
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a t =>
      change a+x*eval x (t.take (n+1))=a+x*eval x t
      rw [ih t (fun k h => cap (k+1) (Nat.succ_lt_succ h))]

private theorem take_bound (p : List Int) (n : Nat) : (p.take n).length≤n := by
  induction n generalizing p with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons x t => exact Nat.succ_le_succ (ih t)

theorem root_degree_count (rs p : List Int) (d : Nat)
    (cap : IntegerDegree.Bound (ListDegree.coefficients p) d)
    (distinct : List.Pairwise (fun a b : Int=>a≠b) rs)
    (roots : ∀ r, r∈rs → eval r p=0)
    {y : Int} (nonzero : eval y p≠0) : rs.length≤d := by
  have rr : ∀ r, r∈rs → eval r (p.take (d+1))=0 :=
    fun r h=>(eval_take p d cap r).trans (roots r h)
  have nz : eval y (p.take (d+1))≠0 :=
    fun w=>nonzero ((eval_take p d cap y).symm.trans w)
  have b := root_count _ _ distinct rr nz
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le b (take_bound _ _))

#print axioms eval_take
#print axioms root_degree_count
#print axioms other_root
#print axioms pack_exact
#print axioms quotient_length
#print axioms root_count
end CoefficientPole.IntegerSynthetic
