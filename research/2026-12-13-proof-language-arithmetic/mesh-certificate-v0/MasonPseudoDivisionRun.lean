import MasonPseudoDivisionStep
set_option autoImplicit false
namespace CoefficientPole.IntegerPseudoDivision
open IntegerSynthetic (eval)
open IntegerDegree (Degree)
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerRowArithmetic (plus scale product plus_eval scale_eval product_eval eval_identifies)
open FinitePolynomialPacking (eval_identical)
open IntegerVanishing (product_nonzero)
open PairArithmetic (asc timesComm distribute zeroTimes)
open SignedOrderCore (slide switch)

def idle (p : List Int) : Step := ⟨1,[],p⟩

def appendStep (s t : Step) : Step :=
  ⟨s.stock*t.stock,plus (scale t.stock s.term) t.term,t.remainder⟩

def run : Nat→List Int→List Int→Step
  | 0,p,_ => idle p
  | f+1,p,q =>
    match runStep p q with
    | none => idle p
    | some s => appendStep s (run f s.remainder q)

def EvalCert (p q : List Int) (s : Step) : Prop :=
  s.stock≠0 ∧ ∀ x,s.stock*eval x p=eval x q*eval x s.term+eval x s.remainder

private theorem idle_cert (p q : List Int) : EvalCert p q (idle p) := by
  refine ⟨?_,?_⟩
  · intro e; cases e
  · intro x
    change (1:Int)*eval x p=eval x q*0+eval x p
    rw [Int.one_mul,Int.mul_zero,PairArithmetic.comm 0,Int.add_zero]

theorem append_cert {p q : List Int} {s t : Step} (h : EvalCert p q s)
    (g : EvalCert s.remainder q t) : EvalCert p q (appendStep s t) := by
  refine ⟨product_nonzero h.1 g.1,?_⟩
  intro x
  change (s.stock*t.stock)*eval x p=
    eval x q*eval x (plus (scale t.stock s.term) t.term)+eval x t.remainder
  rw [plus_eval,scale_eval,distribute]
  calc
    (s.stock*t.stock)*eval x p=t.stock*(s.stock*eval x p) := by rw [timesComm s.stock t.stock,slide]
    _=t.stock*(eval x q*eval x s.term+eval x s.remainder) := congrArg (t.stock*·) (h.2 x)
    _=eval x q*(t.stock*eval x s.term)+(eval x q*eval x t.term+eval x t.remainder) := by
      rw [distribute,switch t.stock (eval x q),g.2]
    _=_ := (asc _ _ _).symm

private theorem width {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

theorem selected {p q : List Int} {s : Step} (h : runStep p q=some s) :
    ∃ i j, lastDegree p=some i ∧ lastDegree q=some j ∧ j≤i ∧ s=makeStep p q j (i-j) := by
  unfold runStep at h
  cases e : lastDegree p with
  | none =>
    cases f : lastDegree q <;> rw [e,f] at h <;> cases h
  | some i =>
    cases f : lastDegree q with
    | none => rw [e,f] at h; cases h
    | some j =>
      rw [e,f] at h
      change (if j≤i then some (makeStep p q j (i-j)) else none)=some s at h
      by_cases ok : j≤i
      · rw [if_pos ok] at h
        exact ⟨i,j,rfl,rfl,ok,(Option.some.inj h).symm⟩
      · rw [if_neg ok] at h
        cases h

theorem step_cert {p q : List Int} {s : Step} (h : runStep p q=some s) : EvalCert p q s := by
  obtain ⟨i,j,P,Q,h,e⟩ := selected h
  have d := decreases ((width h).symm ▸ (last_exact p i).mp P) ((last_exact q j).mp Q)
  refine ⟨e.symm ▸ d.1,?_⟩
  intro x
  have v := eval_identical _ _ (step_identity p q j (i-j)) x
  rw [scale_eval,plus_eval,product_eval] at v
  exact e.symm ▸ v

theorem run_cert (f : Nat) (p q : List Int) : EvalCert p q (run f p q) := by
  induction f generalizing p with
  | zero => exact idle_cert p q
  | succ f ih =>
    cases e : runStep p q with
    | none => rw [run,e]; exact idle_cert p q
    | some step => rw [run,e]; exact append_cert (step_cert e) (ih step.remainder)

def measure (p : List Int) : Nat :=
  match lastDegree p with
  | none => 0
  | some i => i+1

def Low (p : List Int) (j : Nat) : Prop := ∀ k,j≤k → coefficients p k=0

private theorem zero_scan {p : List Int} (e : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have z := last_spec p
  rw [e] at z
  exact z

theorem measure_descends {p q : List Int} {s : Step} (h : runStep p q=some s) :
    measure s.remainder<measure p := by
  obtain ⟨i,j,P,Q,h,e⟩ := selected h
  unfold measure
  rw [P]
  cases k : lastDegree s.remainder with
  | none => exact Nat.zero_lt_succ _
  | some z =>
    have read : lastDegree (makeStep p q j (i-j)).remainder=some z := e ▸ k
    have g := strict_scanned_remainder ((width h).symm ▸ (last_exact p i).mp P) ((last_exact q j).mp Q) read
    exact Nat.succ_lt_succ (width h ▸ g)

private theorem stopped {p q : List Int} {j : Nat}
    (Q : Degree (coefficients q) j) (h : runStep p q=none) : Low p j := by
  cases e : lastDegree p with
  | none => exact fun k _=>zero_scan e k
  | some i =>
    have P := (last_exact p i).mp e
    by_cases l : j≤i
    · obtain ⟨s,z,_⟩ := generated P Q l
      rw [h] at z
      cases z
    · exact fun k hi=>P.1 k (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge l) hi)

theorem run_low (f : Nat) (p q : List Int) {j : Nat} (Q : Degree (coefficients q) j)
    (enough : measure p≤f) : Low (run f p q).remainder j := by
  induction f generalizing p with
  | zero =>
    cases e : lastDegree p with
    | none => exact fun k _=>zero_scan e k
    | some i =>
      unfold measure at enough
      rw [e] at enough
      exact False.elim (Nat.not_succ_le_zero i enough)
  | succ f ih =>
    cases e : runStep p q with
    | none => rw [run,e]; exact stopped Q e
    | some s =>
      rw [run,e]
      have small := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (measure_descends e) enough)
      exact ih s.remainder small

def pseudoDivide (p q : List Int) : Step := run (measure p) p q

theorem pseudo_exact (p q : List Int) {j : Nat} (Q : Degree (coefficients q) j) :
    let s := pseudoDivide p q
    s.stock≠0 ∧ (∀ k, coefficients (scale s.stock p) k=
      coefficients (plus (product q s.term) s.remainder) k) ∧ Low s.remainder j := by
  let f := measure p
  let s := run f p q
  have h := run_cert f p q
  refine ⟨h.1,?_,run_low f p q Q (Nat.le_refl f)⟩
  apply eval_identifies
  intro x
  rw [scale_eval,plus_eval,product_eval]
  exact h.2 x

#print axioms append_cert
#print axioms run_cert
#print axioms measure_descends
#print axioms run_low
#print axioms pseudo_exact
end CoefficientPole.IntegerPseudoDivision

