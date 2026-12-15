import MasonYunRawSquarefree1430
import MasonStripState1405
import MasonStripProfileScale1410
set_option autoImplicit false
namespace CoefficientPole.MasonRawStripReport
open StockDerivativeStrip (Trace Result run removedRows jointStock orderedProduct snapshots stocks_live rows_count terminal_stock)
open ListDegree (lastDegree coefficients last_exact last_spec)
open IntegerRowArithmetic (scale)
open MasonStripDegreeBudget (removedTotal budget)
open StockSquarefree (Squarefree)

structure Report (p : List Int) where
  degree : Nat
  rows : List (List Int)
  degrees : List Nat
  residual : List Nat
  leftStock : Int
  rightStock : Int
  leftLive : leftStock≠0
  rightLive : rightStock≠0
  squarefree : ∀ q,q∈rows → Squarefree q
  degreeReads : rows.map lastDegree = degrees.map some
  total : removedTotal degrees=degree
  everyPositive : ∀ k,k∈degrees → 0<k
  profile : MasonStripState.readProfile rows = some residual
  reconstruct : ∀ k,coefficients (scale leftStock p) k =
    coefficients (scale rightStock (orderedProduct rows)) k

def from_trace {p t : List Int} {n h : Nat} (T : Trace p n t h) : Report p :=
  ⟨n,removedRows T,(budget T).amounts,snapshots T,jointStock T,coefficients t 0,
    stocks_live T,(terminal_stock T).1,MasonYunRawSquarefree.every_emitted T,
    MasonStripLedger.exact_reads T,(budget T).total_exact,(budget T).each_positive,
    MasonStripState.decode_emitted T,(terminal_stock T).2⟩

def compute (p : List Int) : Option (Report p) :=
  (run p).map (fun z=>from_trace z.2.trace)

theorem accepted {p : List Int} {n : Nat} (h : lastDegree p=some n) :
    ∃ r,compute p=some r ∧ r.degree=n := by
  unfold compute run
  split
  · rename_i w
    cases h.symm.trans w
  · rename_i m w
    exact ⟨_,rfl,Option.some.inj (w.symm.trans h)⟩

theorem rejected {p : List Int} (h : lastDegree p=none) : compute p=none := by
  unfold compute run
  split
  · rfl
  · rename_i m w
    cases h.symm.trans w

def readSignature {p : List Int} (R : Report p) : List Nat × List Nat :=
  (R.degrees,R.residual)

theorem raw_signature_agrees {p q : List Int} (a : MasonStripScale.Rel p q) :
    (compute p).map readSignature = (compute q).map readSignature := by
  unfold compute run
  split
  · rename_i u
    split
    · rfl
    · rename_i n v
      cases (MasonStripRunScale.source_scan a).symm.trans u |>.symm.trans v
  · rename_i n u
    split
    · rename_i v
      cases (MasonStripRunScale.source_scan a).symm.trans u |>.symm.trans v
    · apply congrArg some
      apply congrArg₂_pair
      · exact MasonStripProfileScale.same_budget _ _ a
      · exact MasonStripScale.full_snapshots _ _ a
where
  congrArg₂_pair {x y : List Nat} {u v : List Nat} (h : x=y) (j : u=v) :
    (x,u)=(y,v) := h ▸ j ▸ rfl

theorem mixed_report :
    (compute [1,-1,-1,1]).map readSignature = some ([2,1],[3,1,0]) := rfl

#print axioms from_trace
#print axioms compute
#print axioms accepted
#print axioms rejected
#print axioms raw_signature_agrees
#print axioms mixed_report
end CoefficientPole.MasonRawStripReport
