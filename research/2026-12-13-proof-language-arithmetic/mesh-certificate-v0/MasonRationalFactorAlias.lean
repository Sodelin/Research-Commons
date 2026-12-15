import MasonRationalSynthetic
set_option autoImplicit false
namespace CoefficientPole.RationalSynthetic
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale product scale_eval product_eval eval_identifies)
open IntegerVanishing (product_nonzero nonzero_factor)
open PairArithmetic (timesComm asc inverse)
open SignedOrderCore (slide switch timesSub)
open ListDegree (coefficients)

private theorem cancel_live (d x y : Int) (dn : d≠0) (h : d*x=d*y) : x=y := by
  have z : (x-y)*d=0 := by rw [timesComm (x-y),timesSub,h,PairArithmetic.diag]
  have e := (nonzero_factor dn).mp z
  have b := congrArg (fun a=>a+y) e
  change (x-y)+y=0+y at b
  rw [Int.sub_eq_add_neg,asc,PairArithmetic.comm (-y),inverse,Int.add_zero,
    PairArithmetic.comm 0,Int.add_zero] at b
  exact b

private def power (d : Int) : Nat → Int
  | 0 => 1
  | n+1 => d*power d n

private theorem power_live (d : Int) (dn : d≠0) (n : Nat) : power d n≠0 := by
  induction n with
  | zero => intro h; cases h
  | succ n ih => exact product_nonzero dn ih

private theorem stretch_coeff (d w : Int) (p : List Int) (n : Nat) :
    coefficients (stretch d w p) n=(w*power d n)*coefficients p n := by
  induction p generalizing w n with
  | nil => exact (Int.mul_zero _).symm
  | cons a p ih =>
    cases n with
    | zero =>
      change w*a=(w*1)*a
      rw [timesComm w 1,Int.one_mul]
    | succ n =>
      change coefficients (stretch d (w*d) p) n=(w*(d*power d n))*coefficients p n
      rw [ih,slide w d]

private theorem eval_from_coeff (p q : List Int) (h : ∀ n,coefficients p n=coefficients q n)
    (x : Int) : eval x p=eval x q := by
  have all_zero (p : List Int) (h : ∀ n,coefficients p n=0) : eval x p=0 := by
    induction p with
    | nil => rfl
    | cons a p ih =>
      change a+x*eval x p=0
      have a0 : a=0 := h 0
      have k := ih (fun i=>h (i+1))
      rw [a0,k,Int.mul_zero,Int.add_zero]
  induction p generalizing q with
  | nil => exact (all_zero q (fun n=>(h n).symm)).symm
  | cons a p ih =>
    cases q with
    | nil => exact all_zero (a::p) h
    | cons b q =>
      change a+x*eval x p=b+x*eval x q
      have e : a=b := h 0
      rw [e,ih q (fun n=>h (n+1))]

theorem scaled_eval_injective (d : Int) (dn : d≠0) (p q : List Int)
    (h : ∀ x,eval (d*x) p=eval (d*x) q) (x : Int) : eval x p=eval x q := by
  apply eval_from_coeff
  intro n
  have e := eval_identifies (stretch d 1 p) (stretch d 1 q)
    (fun x=>by rw [stretch_eval,stretch_eval,h x]) n
  rw [stretch_coeff,stretch_coeff] at e
  exact cancel_live (1*power d n) _ _ (product_nonzero (by intro q; cases q) (power_live d dn n)) e

private theorem pair_mul (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [←slide (a*b) c d,slide a b c,timesComm b c,←slide a c b,slide (a*c) b d]

theorem factor_converse_eval (d n stock : Int) (dn : d≠0) (live : stock≠0)
    (p q : List Int) (fact : ∀ x,stock*eval x p=(d*x-n)*eval x q) : CrossRoot d n p := by
  let A := (clear d p).1
  let B := (clear d q).1
  let P := (clear d p).2
  let Q := (clear d q).2
  let left := scale (stock*B) P
  let right := scale A (product (factorRow 1 n) Q)
  have e (x : Int) : eval (d*x) left=eval (d*x) right := by
    unfold left right
    rw [scale_eval,scale_eval,product_eval,factor_eval,Int.one_mul]
    have h :=
      calc
        d*((stock*B)*eval (d*x) P)=(stock*B)*(d*eval (d*x) P) := switch _ _ _
        _=(stock*B)*(A*eval x p) := congrArg (fun z=>(stock*B)*z) (clear_eval d x p)
        _=(B*A)*(stock*eval x p) := by rw [timesComm stock B,pair_mul B stock A]
        _=(B*A)*((d*x-n)*eval x q) := congrArg (fun z=>(B*A)*z) (fact x)
        _=(A*(d*x-n))*(B*eval x q) := by rw [timesComm B A,pair_mul A B]
        _=(A*(d*x-n))*(d*eval (d*x) Q) := congrArg (fun z=>(A*(d*x-n))*z) (clear_eval d x q).symm
        _=d*((A*(d*x-n))*eval (d*x) Q) := (switch _ _ _).symm
    exact cancel_live d _ _ dn (h.trans (congrArg (fun z=>d*z) (slide _ _ _)))
  have all := scaled_eval_injective d dn left right e n
  unfold left right at all
  rw [scale_eval,scale_eval,product_eval,factor_eval,Int.one_mul,PairArithmetic.diag,
    PairArithmetic.zeroTimes,Int.mul_zero] at all
  change eval n P=0
  apply (nonzero_factor (product_nonzero live (stock_live d q dn))).mp
  exact (timesComm _ _).trans all

theorem factor_converse_coeff (d n stock : Int) (dn : d≠0) (live : stock≠0)
    (p q : List Int)
    (fact : ∀ k,coefficients (scale stock p) k=coefficients (product (factorRow d n) q) k) :
    CrossRoot d n p := by
  apply factor_converse_eval d n stock dn live p q
  intro x
  have h := eval_from_coeff _ _ fact x
  rw [scale_eval,product_eval,factor_eval] at h
  exact h

theorem alias_forward (n₁ d₁ n₂ d₂ : Int) (d₁live : d₁≠0) (d₂live : d₂≠0)
    (same : n₁*d₂=n₂*d₁) (p : List Int) (root : CrossRoot d₁ n₁ p) :
    CrossRoot d₂ n₂ p := by
  let A := (clear d₁ p).1
  let q := cofactor d₁ n₁ p
  apply factor_converse_eval d₂ n₂ (d₂*A) d₂live
    (product_nonzero d₂live (stock_live d₁ p d₁live)) p (scale d₁ q)
  intro x
  have gap : d₂*(d₁*x-n₁)=d₁*(d₂*x-n₂) := by
    rw [timesSub,timesSub,switch d₂ d₁ x,timesComm d₂ n₁,same,timesComm n₂ d₁]
  rw [scale_eval]
  calc
    (d₂*A)*eval x p=d₂*(A*eval x p) := slide _ _ _
    _=d₂*((d₁*x-n₁)*eval x q) := congrArg (fun z=>d₂*z) (exact_scale_factor_eval d₁ n₁ p root x)
    _=(d₂*(d₁*x-n₁))*eval x q := (slide _ _ _).symm
    _=(d₁*(d₂*x-n₂))*eval x q := congrArg (fun z=>z*eval x q) gap
    _=(d₂*x-n₂)*(d₁*eval x q) := by rw [timesComm d₁ (d₂*x-n₂),slide]

theorem alias_exact (n₁ d₁ n₂ d₂ : Int) (d₁live : d₁≠0) (d₂live : d₂≠0)
    (same : n₁*d₂=n₂*d₁) (p : List Int) : CrossRoot d₁ n₁ p ↔ CrossRoot d₂ n₂ p :=
  ⟨alias_forward n₁ d₁ n₂ d₂ d₁live d₂live same p,
    alias_forward n₂ d₂ n₁ d₁ d₂live d₁live same.symm p⟩

#print axioms scaled_eval_injective
#print axioms factor_converse_eval
#print axioms factor_converse_coeff
#print axioms alias_exact
end CoefficientPole.RationalSynthetic

