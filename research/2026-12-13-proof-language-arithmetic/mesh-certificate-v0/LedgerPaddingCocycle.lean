import LedgerPaddingCanonical
set_option autoImplicit false
namespace LedgerPaddingCocycle
open ModulusZone (Value)
open CoordinateStocks (SameInterval)
open AdjacentSplice (Same plus same_trans)
open LedgerPaddingChains (Chain)
open LedgerOverlayTrail (Board diffValue)
open LedgerOverlayCocycle (cross cross_law)
open LedgerPaddingCanonical (canonical correction)
open JoinAudit (zero)
open SignedOrderCore PairArithmetic

structure Receipt (A B : Board) where
  X : Board
  Y : Board
  u : Value
  v : Value
  leftPad : Chain A X u
  rightPad : Chain B Y v
  span : SameInterval X.grid Y.grid

def amount {A B : Board} (r : Receipt A B) : Value :=
  diffValue (canonical r.X r.Y r.span) (diffValue r.u r.v)

theorem exact_amount {A B : Board} (r : Receipt A B) :
    Same (amount r) (diffValue A.total B.total) :=
  correction r.leftPad r.rightPad r.span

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

theorem compose {A B C : Board} (r : Receipt A B) (s : Receipt B C) :
    Same (plus (amount r) (amount s)) (diffValue A.total C.total) :=
  same_trans (GaugeReplay.carryAdd (exact_amount r) (exact_amount s)) (diff_comp _ _ _)

theorem compose_checked {A B C : Board} (r : Receipt A B) (s : Receipt B C) (t : Receipt A C) :
    Same (plus (amount r) (amount s)) (amount t) :=
  same_trans (compose r s) (exact_amount t).symm

theorem repair_middle {A B B' C : Board} (r : Receipt A B) (s : Receipt B' C) :
    Same (plus (plus (amount r) (diffValue B.total B'.total)) (amount s))
      (diffValue A.total C.total) := by
  have c := same_trans (GaugeReplay.carryAdd (exact_amount r) rfl) (diff_comp A.total B.total B'.total)
  exact same_trans (GaugeReplay.carryAdd c (exact_amount s)) (diff_comp _ _ _)

private theorem regroup (x y z : Value) : Same (plus (plus x y) z) (plus (plus x z) y) := by
  change ((x.v*y.d+y.v*x.d)*z.d+z.v*(x.d*y.d))*((x.d*z.d)*y.d)=
    ((x.v*z.d+z.v*x.d)*y.d+y.v*(x.d*z.d))*((x.d*y.d)*z.d)
  rw [distributeLeft (x.v*y.d) (y.v*x.d),distributeLeft (x.v*z.d) (z.v*x.d),asc,asc]
  rw [comm ((z.v*x.d)*y.d)]
  apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _

private theorem peel (x y t : Value) (h : Same (plus x y) t) : Same (diffValue t x) y := by
  have w : (x.v*y.d+y.v*x.d)*t.d=t.v*(x.d*y.d) := h
  have s := congrArg (fun z : Int => z-x.v*(y.d*t.d)) w
  dsimp only at s
  rw [distributeLeft,slide x.v y.d t.d,comm (x.v*(y.d*t.d)),Int.sub_eq_add_neg,asc,
      inverse,Int.add_zero] at s
  change (t.v*x.d-x.v*t.d)*y.d=y.v*(t.d*x.d)
  calc
    _ = t.v*(x.d*y.d)-x.v*(y.d*t.d) := by
      rw [subTimes,slide t.v x.d y.d,slide x.v t.d y.d,timesComm t.d y.d]
    _ = y.v*(t.d*x.d) := by rw [←s,slide,timesComm x.d t.d]

/-- When different inner middle tables are used, their discrepancy is
    exactly the error left by blindly adding the two corrected receipts. -/
theorem omitted_middle {A B B' C : Board} (r : Receipt A B) (s : Receipt B' C) :
    Same (diffValue (diffValue A.total C.total) (plus (amount r) (amount s)))
      (diffValue B.total B'.total) :=
  peel _ _ _ (same_trans (regroup _ _ _).symm (repair_middle r s))

private theorem zero_diff_iff (x y : Value) : Same (diffValue x y) zero ↔ Same x y := by
  change (cross x y)*1=0*(x.d*y.d) ↔ x.v*y.d=y.v*x.d
  rw [timesComm (cross x y) 1,Int.one_mul,zeroTimes,cross]
  constructor
  · intro h
    have e := congrArg (fun a : Int => a+y.v*x.d) h
    dsimp only at e
    rw [Int.sub_eq_add_neg,asc,comm (-(y.v*x.d)),inverse,Int.add_zero,comm 0,Int.add_zero] at e
    exact e
  intro h
  rw [h,diag]

theorem compose_iff_middle {A B B' C : Board} (r : Receipt A B) (s : Receipt B' C) :
    Same (plus (amount r) (amount s)) (diffValue A.total C.total) ↔
      Same B.total B'.total := by
  have e := omitted_middle r s
  have x := zero_diff_iff (diffValue A.total C.total) (plus (amount r) (amount s))
  have y := zero_diff_iff B.total B'.total
  exact ⟨fun h => y.mp (same_trans e.symm (x.mpr h.symm)),
    fun h => (x.mp (same_trans e (y.mpr h))).symm⟩

#print axioms exact_amount
#print axioms compose
#print axioms compose_checked
#print axioms repair_middle
#print axioms omitted_middle
#print axioms compose_iff_middle
end LedgerPaddingCocycle
