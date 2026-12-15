import MasonSquarefreeStripBase1400
import MasonStripDegreeBudget1400
import MasonRosterSquarefree1415
set_option autoImplicit false
namespace CoefficientPole.MasonStripOneHop
open StockDerivativeStrip (Trace Result next)
open StockSquarefree (Squarefree)
open ListDegree (coefficients lastDegree last_exact)

theorem terminal_count {p z : List Int} {d h : Nat} (T : Trace p d z h) :
    (h=0) ↔ (d=0) := by
  cases T with
  | stop D => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | hop D C l V => exact ⟨fun v=>Nat.noConfusion v,fun v=>Nat.noConfusion v⟩

private def oneHopLogic {p z : List Int} {n h : Nat} (T : Trace p n z h)
    (hp : 0<n) : (h=1) ↔ Squarefree p :=
  match T with
  | .stop _ => False.elim (Nat.not_lt_zero 0 hp)
  | .hop _ _ _ V =>
    let e := (last_exact _ _).mpr (MasonStripDegreeBudget.current V)
    ⟨fun q => e.trans (congrArg some ((terminal_count V).mp (Nat.succ.inj q))),
      fun q => congrArg Nat.succ ((terminal_count V).mpr (Option.some.inj (e.symm.trans q)))⟩

theorem one_hop {p z : List Int} {n h : Nat} (T : Trace p (n+1) z h) :
    (h=1) ↔ Squarefree p :=
  oneHopLogic T (Nat.zero_lt_succ n)

/-- This use of length is of the checked trace, not a fuel parameter. -/
theorem actual_one_hop {p : List Int} {n : Nat} {z : Result p (n+1)} :
    (z.count=1) ↔ Squarefree p :=
  one_hop z.trace

def constantQuotient {g p : List Int}
    (D : IntegerDegree.Degree (coefficients g) 0)
    (B : StockPolynomialPacking.Divides g p) : MasonStripScale.Rel p B.q := by
  open IntegerRowArithmetic in
  refine ⟨B.stock,coefficients g 0,B.live,D.2,fun k=>?_⟩
  have gc (j : Nat) : coefficients g j = coefficients [coefficients g 0] j := by
    cases j with
    | zero => rfl
    | succ n => exact D.1 (n+1) (Nat.zero_lt_succ _)
  have e := eval_identifies (scale B.stock p) (scale (coefficients g 0) B.q) (fun x=>by
    have A := FinitePolynomialPacking.eval_identical _ _ B.exact x
    rw [scale_eval,product_eval,FinitePolynomialPacking.eval_identical _ _ gc x] at A
    have H : IntegerSynthetic.eval x [coefficients g 0] = coefficients g 0 := by
      change coefficients g 0 + x*0=coefficients g 0
      rw [Int.mul_zero,Int.add_zero]
    rw [H] at A
    exact (scale_eval _ _ _).trans (A.trans (scale_eval _ _ _).symm)) k
  exact (scale_coeff _ _ _).symm.trans (e.trans (scale_coeff _ _ _))

theorem constant_removal_preserves {g p : List Int}
    (D : IntegerDegree.Degree (coefficients g) 0)
    (B : StockPolynomialPacking.Divides g p) (S : Squarefree p) :
    Squarefree B.q :=
  StockRosterSquarefree.squarefree_rel (MasonStripScale.flip (constantQuotient D B)) S

#print axioms terminal_count
#print axioms one_hop
#print axioms actual_one_hop
#print axioms constantQuotient
#print axioms constant_removal_preserves
end CoefficientPole.MasonStripOneHop
