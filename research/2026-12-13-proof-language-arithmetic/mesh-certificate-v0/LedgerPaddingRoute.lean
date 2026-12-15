import LedgerPaddingCocycle
set_option autoImplicit false
namespace LedgerPaddingRoute
open ModulusZone (Value)
open AdjacentSplice (Same plus same_trans)
open LedgerOverlayTrail (Board diffValue)
open LedgerPaddingCocycle (Receipt amount exact_amount)
open LedgerOverlayCocycle (cross cross_law)
open SignedOrderCore PairArithmetic

/-- Every link is a concrete padded comparison with its own independently
    supplied outer span. Middle boards may even have different spans. -/
inductive Route : Board → Board → Type where
  | one {A B : Board} (r : Receipt A B) : Route A B
  | next {A B C D : Board} (tail : Route A B) (r : Receipt C D) : Route A D

/-- No intermediate or final spelling is selected. A local middle
    correction is accepted by rational equality of the actual readouts. -/
inductive Evaluates : {A B : Board} → Route A B → Value → Prop where
  | first {A B : Board} {r : Receipt A B} {v : Value}
      (h : Same v (amount r)) : Evaluates (.one r) v
  | extend {A B C D : Board} {tail : Route A B} {r : Receipt C D} {x y z total : Value}
      (h : Evaluates tail x)
      (middle : Same y (diffValue B.total C.total))
      (next : Same z (amount r))
      (out : Same total (plus (plus x y) z)) :
      Evaluates (.next tail r) total

private theorem diff_comp (x y z : Value) :
    Same (plus (diffValue x y) (diffValue y z)) (diffValue x z) := by
  let D := x.d*z.d
  change (cross x y*(y.d*z.d)+cross y z*(x.d*y.d))*D =
    cross x z*((x.d*y.d)*(y.d*z.d))
  have a : cross x y*(y.d*z.d)+cross y z*(x.d*y.d)=y.d*(z.d*cross x y+x.d*cross y z) := by
    rw [distribute]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [a,←cross_law]
  apply anti <;> simp only [D,slide,timesComm,switch] <;> exact refl _

private theorem combine {A B C D : Board} {x y z : Value} (r : Receipt C D)
    (p : Same x (diffValue A.total B.total)) (q : Same y (diffValue B.total C.total))
    (s : Same z (amount r)) :
    Same (plus (plus x y) z) (diffValue A.total D.total) := by
  have e := same_trans (GaugeReplay.carryAdd p q) (diff_comp A.total B.total C.total)
  exact same_trans (GaugeReplay.carryAdd e (same_trans s (exact_amount r))) (diff_comp _ _ _)

theorem sound {A B : Board} {r : Route A B} {v : Value} (h : Evaluates r v) :
    Same v (diffValue A.total B.total) := by
  induction h with
  | first h => exact same_trans h (exact_amount _)
  | extend _ middle next out ih => exact same_trans out (combine _ ih middle next)

/-- Stronger than existence of some evaluator: every rational spell-out
    of the endpoint difference validates, even with nonreduced stocks. -/
theorem complete {A B : Board} (r : Route A B) {v : Value}
    (h : Same v (diffValue A.total B.total)) : Evaluates r v := by
  induction r generalizing v with
  | one p => exact .first (same_trans h (exact_amount p).symm)
  | @next B C D tail p ih =>
    have starting : Evaluates tail (diffValue A.total B.total) := ih rfl
    have good := combine (A:=A) (B:=B) (C:=C) (D:=D) p
      (x:=diffValue A.total B.total) (y:=diffValue B.total C.total) (z:=amount p) rfl rfl rfl
    exact .extend starting rfl rfl (same_trans h good.symm)

theorem checker_iff {A B : Board} (r : Route A B) (v : Value) :
    Evaluates r v ↔ Same v (diffValue A.total B.total) :=
  ⟨sound,complete r⟩

theorem route_independent {A B : Board} {r s : Route A B} {x y : Value}
    (h : Evaluates r x) (g : Evaluates s y) : Same x y :=
  same_trans (sound h) (sound g).symm

theorem substitute_route {A B : Board} {r s : Route A B} {x y : Value}
    (h : Evaluates r x) (e : Same x y) : Evaluates s y :=
  complete s (same_trans e.symm (sound h))

#print axioms sound
#print axioms complete
#print axioms checker_iff
#print axioms route_independent
#print axioms substitute_route
end LedgerPaddingRoute
