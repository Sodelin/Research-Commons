import MasonStripScale1405
set_option autoImplicit false
namespace CoefficientPole.MasonStripRunScale
open MasonStripScale (Rel flip same_degree full_snapshots)
open ListDegree (coefficients lastDegree last_exact last_spec)
open StockDerivativeStrip (run snapshots)
open IntegerVanishing (product_nonzero nonzero_factor)
open PairArithmetic SignedOrderCore

def trans {p q z : List Int} (a : Rel p q) (b : Rel q z) : Rel p z := by
  refine ⟨b.s*a.s,a.t*b.t,product_nonzero b.ns a.ns,product_nonzero a.nt b.nt,fun k=>?_⟩
  rw [slide b.s a.s,a.eq,switch b.s a.t,b.eq,←slide a.t b.t]

theorem source_scan {p q : List Int} (r : Rel p q) : lastDegree p=lastDegree q := by
  have impossible {p q : List Int} {j : Nat} (r : Rel p q)
      (a : lastDegree p=none) (b : lastDegree q=some j) : False := by
    have h := last_spec p
    rw [a] at h
    exact product_nonzero r.nt ((last_exact q j).mp b).2
      ((r.eq j).symm.trans ((congrArg (r.s*·) (h j)).trans (Int.mul_zero _)))
  cases a : lastDegree p with
  | none =>
    cases b : lastDegree q with
    | none => rfl
    | some j => exact False.elim (impossible r a b)
  | some i =>
    cases b : lastDegree q with
    | none => exact False.elim (impossible (flip r) b a)
    | some j => exact congrArg some (same_degree r ((last_exact p i).mp a) ((last_exact q j).mp b))

theorem actual_run {p q : List Int} (r : Rel p q) :
    (run p).map (fun z=>snapshots z.2.trace) =
    (run q).map (fun z=>snapshots z.2.trace) := by
  unfold run
  split
  · rename_i h
    split
    · rfl
    · rename_i j eq
      cases (source_scan r).symm.trans h |>.symm.trans eq
  · rename_i i h
    split
    · rename_i eq
      cases (source_scan r).symm.trans h |>.symm.trans eq
    · apply congrArg some
      exact full_snapshots _ _ r

#print axioms trans
#print axioms source_scan
#print axioms actual_run
end CoefficientPole.MasonStripRunScale
