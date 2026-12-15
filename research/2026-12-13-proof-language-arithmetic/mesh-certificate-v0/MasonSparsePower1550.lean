import MasonExternalSparseEquiv1540
import MasonCompactDomain1540
set_option autoImplicit false
namespace CoefficientPole.MasonSparsePower
open StockSparseBasis (Entry taggedProduct)
open StockSparsePadding (Shape)
open MasonExternalSparse (Packet external_agrees actual_iff)
open PolynomialPowerWronskian (power)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product_eval scale_eval eval_identifies)
open ListDegree (coefficients)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)

def retag (m : Nat) (es : List Entry) : List Entry := es.map (fun e=>(e.1*m,e.2))

theorem same_rows (m : Nat) (es : List Entry) :
    (retag m es).map Prod.snd=es.map Prod.snd := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (e.2::·) ih

private theorem from_map {m : Nat} {es : List Entry} {e : Entry} (H : e∈retag m es) :
    ∃ prior,prior∈es ∧ e=(prior.1*m,prior.2) := by
  induction es with
  | nil => cases H
  | cons x xs ih =>
    cases H with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ h =>
      obtain ⟨p,P,e⟩ := ih h
      exact ⟨p,.tail _ P,e⟩

theorem ordered {m : Nat} (hp : 0<m) {es : List Entry}
    (H : es.Pairwise (fun a b=>a.1<b.1)) :
    (retag m es).Pairwise (fun a b=>a.1<b.1) := by
  induction H with
  | nil => exact .nil
  | @cons e es later H ih =>
    apply List.Pairwise.cons
    · intro x h
      obtain ⟨p,P,rfl⟩ := from_map h
      exact Nat.mul_lt_mul_of_pos_right (later p P) hp
    · exact ih

theorem shape {m len : Nat} (hp : 0<m) {es : List Entry} (S : Shape 1 len es) :
    Shape 1 (len*m) (retag m es) := by
  refine ⟨fun e h=>?_,ordered hp S.ordered⟩
  obtain ⟨p,P,rfl⟩ := from_map h
  obtain ⟨l,r,scan⟩ := S.members p P
  refine ⟨Nat.mul_pos l hp,?_,scan⟩
  have t := Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Nat.one_add len ▸ r))
  exact (Nat.one_add (len*m)).symm ▸ Nat.lt_succ_of_le t

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem powProd (s t : Int) (n : Nat) : (s*t)^n=s^n*t^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ s,Int.pow_succ t,ih,grid]

private theorem powPlus (x : Int) (n k : Nat) : x^(n+k)=x^n*x^k := by
  induction k with
  | zero => exact (timesComm _ 1).trans (Int.one_mul _) |>.symm
  | succ k ih =>
    rw [Nat.add_succ,Int.pow_succ,Int.pow_succ x k,ih,slide]

private theorem powExp (x : Int) (n k : Nat) : x^(n*k)=(x^n)^k := by
  induction k with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih => rw [Nat.mul_succ,powPlus,ih,Int.pow_succ]

private theorem oneEval (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem evalPow (p : List Int) (k : Nat) (x : Int) : eval x (power p k)=(eval x p)^k := by
  induction k with
  | zero => exact oneEval x
  | succ k ih =>
    change eval x (IntegerRowArithmetic.product p (power p k))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

theorem eval_retag (m : Nat) (es : List Entry) (x : Int) :
    eval x (taggedProduct (retag m es)) = (eval x (taggedProduct es))^m := by
  induction es with
  | nil =>
    change eval x [1]=(eval x [1])^m
    rw [oneEval]
    induction m with
    | zero => rfl
    | succ m ih => rw [Int.pow_succ,←ih,Int.one_mul]
  | cons e es ih =>
    change eval x (IntegerRowArithmetic.product (power e.2 (e.1*m)) (taggedProduct (retag m es)))=
      (eval x (IntegerRowArithmetic.product (power e.2 e.1) (taggedProduct es)))^m
    rw [product_eval,product_eval,evalPow,evalPow,ih,powExp,powProd]

private theorem powLive {s : Int} (h : s≠0) (m : Nat) : s^m≠0 := by
  induction m with
  | zero => exact (by decide : (1:Int)≠0)
  | succ m ih => rw [Int.pow_succ]; exact product_nonzero ih h

/-- Per-row validation is unchanged. Only exponent tags and stock
    arithmetic change when raising a certified source to a power. -/
def packet {p : List Int} {es : List Entry} (P : Packet p es) (m : Nat) :
    Packet (power p m) (retag m es) := by
  have e := same_rows m es
  refine ⟨e.symm ▸ P.positivePrimitive,?_,e.symm ▸ P.pairwiseRows,
    P.l^m,P.r^m,powLive P.leftLive m,powLive P.rightLive m,?_⟩
  · intro q h
    exact P.squarefreeRows q (e ▸ h)
  · apply eval_identifies
    intro x
    have H := FinitePolynomialPacking.eval_identical _ _ P.identity x
    rw [scale_eval,scale_eval] at H
    rw [scale_eval,evalPow,scale_eval,eval_retag,←powProd,←powProd,H]

theorem actual_power {p : List Int} {O : MasonCompactReport.Output p}
    (H : MasonCompactReport.compute p=some O) (m : Nat) (M : 0<m) :
    ∃ R : MasonCompactReport.Output (power p m),
      MasonCompactReport.compute (power p m)=some R ∧ R.entries=retag m O.entries := by
  obtain ⟨len,S,⟨P⟩⟩ := actual_iff.mp ⟨O,H,rfl⟩
  exact external_agrees (shape M S) (packet P m)

theorem zero_power (p : List Int) :
    ∃ R : MasonCompactReport.Output (power p 0),
      MasonCompactReport.compute (power p 0)=some R ∧ R.entries=[] := by
  let A := MasonCompactDomain.verified (p:=power p 0) ⟨0,(by decide : (1:Int)≠0)⟩
  exact ⟨A.1,A.2,(MasonCompactDomain.empty_iff_constant A.2).mpr rfl⟩

#print axioms shape
#print axioms eval_retag
#print axioms packet
#print axioms actual_power
#print axioms zero_power
end CoefficientPole.MasonSparsePower
