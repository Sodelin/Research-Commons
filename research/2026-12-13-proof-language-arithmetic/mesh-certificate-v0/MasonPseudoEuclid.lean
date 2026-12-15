import MasonPseudoDivisionRun
import MasonStockPacking1250
set_option autoImplicit false
namespace CoefficientPole.IntegerPseudoEuclid
open IntegerPseudoDivision (pseudoDivide run_cert pseudo_exact Low)
open IntegerSynthetic (eval)
open IntegerDegree (Degree)
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerRowArithmetic (plus scale product plus_eval scale_eval product_eval eval_identifies)
open PairArithmetic (timesComm asc comm distribute distributeLeft inverse)
open SignedOrderCore (slide switch timesSub timesNeg)

structure Terminal where
  row : List Int
  u : List Int
  v : List Int

private def base (p : List Int) : Terminal := ⟨p,[1],[]⟩

private def update (step : IntegerPseudoDivision.Step) (r : Terminal) : Terminal :=
  ⟨r.row,scale step.stock r.v,plus r.u (scale (-1) (product step.term r.v))⟩

def run : Nat→List Int→List Int→Terminal
  | 0,p,_ => base p
  | f+1,p,q =>
    match lastDegree q with
    | none => base p
    | some _ =>
      let s := pseudoDivide p q
      update s (run f q s.remainder)

def combine (p q : List Int) : Terminal := run (IntegerPseudoDivision.measure q) p q

def Represents (p q : List Int) (r : Terminal) : Prop :=
  ∀ x,eval x r.row=eval x p*eval x r.u+eval x q*eval x r.v

private theorem base_rep (p q : List Int) : Represents p q (base p) := by
  intro x
  change eval x p=eval x p*(1+x*0)+eval x q*0
  rw [Int.mul_zero,Int.add_zero,Int.mul_zero,Int.add_zero,timesComm (eval x p) 1,Int.one_mul]

private theorem subtract_to (a b c : Int) (h : a=b+c) : c=a-b := by
  rw [h,Int.sub_eq_add_neg,comm b c,asc,inverse,Int.add_zero]

private theorem update_rep (p q : List Int) (r : Terminal)
    (h : Represents q (pseudoDivide p q).remainder r) :
    Represents p q (update (pseudoDivide p q) r) := by
  intro x
  let s := pseudoDivide p q
  let P := eval x p
  let Q := eval x q
  let U := eval x r.u
  let V := eval x r.v
  let T := eval x s.term
  have cert := (run_cert (IntegerPseudoDivision.measure p) p q).2 x
  have rEval : eval x s.remainder=s.stock*P-Q*T := subtract_to _ _ _ cert
  change eval x r.row=P*eval x (scale s.stock r.v)+Q*eval x (plus r.u (scale (-1) (product s.term r.v)))
  rw [scale_eval,plus_eval,scale_eval,product_eval]
  have ne (z : Int) : (-1)*z= -z := by rw [timesComm (-1),timesNeg,timesComm z 1,Int.one_mul]
  rw [ne]
  calc
    eval x r.row=Q*U+eval x s.remainder*V := h x
    _=Q*U+(s.stock*P-Q*T)*V := congrArg (fun z=>Q*U+z*V) rEval
    _=Q*U+(P*(s.stock*V)-Q*(T*V)) := by
      rw [SignedOrderCore.subTimes,slide (s.stock),switch s.stock P V,slide Q]
    _=P*(s.stock*V)+Q*(U+ -(T*V)) := by
      rw [Int.sub_eq_add_neg,←asc,comm (Q*U),asc,distribute,timesNeg]

theorem run_rep (f : Nat) (p q : List Int) : Represents p q (run f p q) := by
  induction f generalizing p q with
  | zero => exact base_rep p q
  | succ f ih =>
    cases e : lastDegree q with
    | none => rw [run,e]; exact base_rep p q
    | some j => rw [run,e]; exact update_rep p q _ (ih q (pseudoDivide p q).remainder)

theorem combine_coeff (p q : List Int) (k : Nat) :
    coefficients (combine p q).row k=
      coefficients (plus (product p (combine p q).u) (product q (combine p q).v)) k := by
  apply eval_identifies
  intro x
  rw [plus_eval,product_eval,product_eval]
  exact run_rep (IntegerPseudoDivision.measure q) p q x

private theorem remainder_measure {p : List Int} {j : Nat} (low : Low p j) : IntegerPseudoDivision.measure p≤j := by
  unfold IntegerPseudoDivision.measure
  cases e : lastDegree p with
  | none => exact Nat.zero_le _
  | some i =>
    have d := (last_exact p i).mp e
    exact Nat.lt_of_not_ge (fun b=>d.2 (low i b))

theorem euclidean_decreases (p q : List Int) {j : Nat} (h : lastDegree q=some j) :
    IntegerPseudoDivision.measure (pseudoDivide p q).remainder<IntegerPseudoDivision.measure q := by
  have lo := (pseudo_exact p q ((last_exact q j).mp h)).2.2
  have e : IntegerPseudoDivision.measure q=j+1 := by unfold IntegerPseudoDivision.measure; rw [h]
  exact e.symm ▸ Nat.lt_succ_of_le (remainder_measure lo)

def Live (p : List Int) : Prop := ∃ k,coefficients p k≠0

private theorem zero_unscanned {p : List Int} (eq : lastDegree p=none) : ¬Live p := by
  intro ⟨k,h⟩
  have zero := last_spec p
  rw [eq] at zero
  exact h (zero k)

theorem run_live (f : Nat) (p q : List Int) (enough : IntegerPseudoDivision.measure q≤f)
    (oneLive : Live p ∨ Live q) : Live (run f p q).row := by
  induction f generalizing p q with
  | zero =>
    cases e : lastDegree q with
    | none => exact oneLive.resolve_right (zero_unscanned e)
    | some j =>
      unfold IntegerPseudoDivision.measure at enough
      rw [e] at enough
      exact False.elim (Nat.not_succ_le_zero _ enough)
  | succ f ih =>
    cases e : lastDegree q with
    | none =>
      rw [run,e]
      exact oneLive.resolve_right (zero_unscanned e)
    | some j =>
      rw [run,e]
      have le := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (euclidean_decreases p q e) enough)
      exact ih q (pseudoDivide p q).remainder le (.inl ⟨j,((last_exact q j).mp e).2⟩)

theorem combine_live (p q : List Int) (oneLive : Live p ∨ Live q) :
    Live (combine p q).row :=
  run_live (IntegerPseudoDivision.measure q) p q (Nat.le_refl _) oneLive

def constant_bezout (p q : List Int)
    (h : Degree (coefficients (combine p q).row) 0) : StockPolynomialPacking.Bezout p q where
  stock := coefficients (combine p q).row 0
  live := h.2
  u := (combine p q).u
  v := (combine p q).v
  exact := by
    intro k
    have e := (combine_coeff p q k).symm
    cases k with
    | zero => exact e
    | succ k => exact e.trans (h.1 (k+1) (Nat.zero_lt_succ _))

#print axioms run_rep
#print axioms combine_coeff
#print axioms euclidean_decreases
#print axioms combine_live
#print axioms constant_bezout
end CoefficientPole.IntegerPseudoEuclid

