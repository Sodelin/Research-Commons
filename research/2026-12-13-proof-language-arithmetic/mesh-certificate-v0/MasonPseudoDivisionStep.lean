import MasonFiniteFactorDegrees
set_option autoImplicit false
namespace CoefficientPole.IntegerPseudoDivision
open IntegerRowArithmetic (scale plus product product_coeff plus_coeff scale_coeff)
open IntegerDegree (Degree)
open IntegerHost (rules)
open ListDegree (coefficients lastDegree last_exact last_spec)
open FiniteFactorDegrees (scale_degree product_degree)
open PairArithmetic (timesComm asc comm inverse)
open SignedOrderCore (timesNeg)

def monomial : Nat→List Int
  | 0 => [1]
  | n+1 => 0::monomial n

theorem monomial_degree (s : Nat) :
    Degree (coefficients (monomial s)) s ∧ coefficients (monomial s) s=1 := by
  induction s with
  | zero =>
    refine ⟨⟨?_,?_⟩,rfl⟩
    · intro k h
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ h)
      | succ k => rfl
    · intro h; cases h
  | succ s ih =>
    refine ⟨⟨?_,ih.1.2⟩,ih.2⟩
    intro k h
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => exact ih.1.1 k (Nat.lt_of_succ_lt_succ h)

structure Step where
  stock : Int
  term : List Int
  remainder : List Int

def makeStep (p q : List Int) (j s : Nat) : Step :=
  let b := coefficients q j
  let a := coefficients p (j+s)
  let Q := scale a (monomial s)
  ⟨b,Q,plus (scale b p) (scale (-1) (product q Q))⟩

private theorem negOne (x : Int) : (-1)*x= -x := by
  rw [timesComm (-1),timesNeg,timesComm x 1,Int.one_mul]

theorem step_identity (p q : List Int) (j s k : Nat) :
    coefficients (scale (makeStep p q j s).stock p) k=
      coefficients (plus (product q (makeStep p q j s).term) (makeStep p q j s).remainder) k := by
  let out := makeStep p q j s
  let t := product q out.term
  change coefficients (scale out.stock p) k=
    coefficients (plus t (plus (scale out.stock p) (scale (-1) t))) k
  rw [plus_coeff,plus_coeff,scale_coeff (-1),negOne,←asc,comm (coefficients t k),
    asc,inverse,Int.add_zero]

theorem decreases {p q : List Int} {j s : Nat}
    (P : Degree (coefficients p) (j+s)) (Q : Degree (coefficients q) j) :
    (makeStep p q j s).stock≠0 ∧
      (∀ k, j+s≤k → coefficients (makeStep p q j s).remainder k=0) := by
  let b := coefficients q j
  let a := coefficients p (j+s)
  let u := scale a (monomial s)
  let qu := product q u
  have U : Degree (coefficients u) s := (scale_degree a P.2 _ _).mpr (monomial_degree s).1
  have t : coefficients u s=a := by
    unfold u
    rw [scale_coeff,(monomial_degree s).2,timesComm a 1,Int.one_mul]
  have prod := product_degree Q U
  have top : coefficients qu (j+s)=b*a :=
    ((product_coeff q u (j+s)).trans (CoefficientPole.Degree.top_mul (A:=rules)
      (p:=coefficients q) (q:=coefficients u) Q.1 U.1)).trans (congrArg (fun z=>b*z) t)
  refine ⟨Q.2,?_⟩
  intro k hi
  change coefficients (plus (scale b p) (scale (-1) qu)) k=0
  rw [plus_coeff,scale_coeff,scale_coeff,negOne]
  by_cases e : j+s=k
  · rw [←e,top]
    exact inverse _
  · have g := Nat.lt_of_le_of_ne hi e
    rw [P.1 k g,prod.1 k g,Int.mul_zero,Int.neg_zero,Int.add_zero]

theorem strict_scanned_remainder {p q : List Int} {j s k : Nat}
    (P : Degree (coefficients p) (j+s)) (Q : Degree (coefficients q) j)
    (read : lastDegree (makeStep p q j s).remainder=some k) : k<j+s := by
  apply Nat.lt_of_not_ge
  intro contra
  exact ((last_exact _ _).mp read).2 ((decreases P Q).2 k contra)

theorem constant_only_zero {p q : List Int}
    (P : Degree (coefficients p) 0) (Q : Degree (coefficients q) 0) (k : Nat) :
    coefficients (makeStep p q 0 0).remainder k=0 :=
  (decreases P Q).2 k (Nat.zero_le _)

def runStep (p q : List Int) : Option Step :=
  match lastDegree p,lastDegree q with
  | some i,some j => if j≤i then some (makeStep p q j (i-j)) else none
  | _,_ => none

private theorem width {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

theorem generated {p q : List Int} {i j : Nat} (P : Degree (coefficients p) i)
    (Q : Degree (coefficients q) j) (h : j≤i) :
    ∃ out, runStep p q=some out ∧ out.stock≠0 ∧
      (∀ k, coefficients (scale out.stock p) k=coefficients (plus (product q out.term) out.remainder) k) ∧
      (∀ k,i≤k → coefficients out.remainder k=0) := by
  let out := makeStep p q j (i-j)
  refine ⟨out,?_,?_⟩
  · unfold runStep out
    rw [(last_exact p i).mpr P,(last_exact q j).mpr Q]
    change (if j≤i then some (makeStep p q j (i-j)) else none)=some (makeStep p q j (i-j))
    exact if_pos h
  · have d := decreases ((width h).symm ▸ P) Q
    exact ⟨d.1,step_identity p q j (i-j),fun k e=>d.2 k ((width h).symm ▸ e)⟩

#print axioms monomial_degree
#print axioms step_identity
#print axioms decreases
#print axioms strict_scanned_remainder
#print axioms generated
end CoefficientPole.IntegerPseudoDivision

