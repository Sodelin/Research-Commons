import LedgerPaddingTransport
set_option autoImplicit false
namespace LedgerPaddingChains
open ModulusZone (Value)
open CoordinateStocks (Native)
open AdjacentSplice (Adj Same read plus same_trans)
open ArbitraryTag (Table)
open LedgerOverlayCocycle (cross)
open LedgerOverlayTrail (Board Trail diffValue signed_total)
open LedgerPaddingTransport (spliceBoard splice_total diff_add)
open JoinAudit (zero)
open SignedOrderCore PairArithmetic

private theorem sum_assoc (x y z : Value) : Same (plus (plus x y) z) (plus x (plus y z)) := by
  dsimp only [Same,plus]
  rw [distributeLeft (x.v*y.d) (y.v*x.d) z.d,
    distributeLeft (y.v*z.d) (z.v*y.d) x.d,asc]
  apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _

private theorem sum_comm (x y : Value) : Same (plus x y) (plus y x) := by
  change (x.v*y.d+y.v*x.d)*(y.d*x.d)=(y.v*x.d+x.v*y.d)*(x.d*y.d)
  rw [comm (x.v*y.d),timesComm y.d x.d]

private theorem sum_zero (x : Value) : Same (plus x zero) x := by
  change (x.v*1+0*x.d)*x.d=x.v*(x.d*1)
  rw [zeroTimes,Int.add_zero,timesComm x.v 1,timesComm x.d 1,Int.one_mul,Int.one_mul]

private theorem minus_add (x y : Value) :
    Same (plus (plus x y) (OrientedCut.neg y)) x := by
  change ((x.v*y.d+y.v*x.d)*y.d+(-y.v)*(x.d*y.d))*x.d=x.v*((x.d*y.d)*y.d)
  rw [distributeLeft (x.v*y.d) (y.v*x.d) y.d,timesComm (-y.v),timesNeg]
  have e : y.v*x.d*y.d=(x.d*y.d)*y.v := by
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [e,asc,inverse,Int.add_zero]
  apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _

private theorem negate {x y : Value} (h : Same x y) :
    Same (OrientedCut.neg x) (OrientedCut.neg y) := by
  change (-x.v)*y.d=(-y.v)*x.d
  change x.v*y.d=y.v*x.d at h
  rw [timesComm (-x.v) y.d,timesComm (-y.v) x.d,timesNeg,timesNeg,
    timesComm y.d x.v,timesComm x.d y.v,h]

private theorem formal_difference (x y : Value) :
    diffValue x y=plus x (OrientedCut.neg y) := by
  unfold diffValue plus OrientedCut.neg cross
  congr 1
  change x.v*y.d-y.v*x.d=x.v*y.d+(-y.v)*x.d
  rw [Int.sub_eq_add_neg,timesComm (-y.v),timesNeg,timesComm x.d y.v]

private theorem carryDiff {x y a b : Value} (u : Same x a) (v : Same y b) :
    Same (diffValue x y) (diffValue a b) := by
  rw [formal_difference,formal_difference]
  exact GaugeReplay.carryAdd u (negate v)

/-- No operation on spans without the corresponding actual native
    adjacency and tagged padding table. Current graph after each step is
    the saturating graph returned by the actual splice. -/
inductive Chain : Board → Board → Value → Prop where
  | self (A : Board) : Chain A A zero
  | right {A B : Board} {u : Value} (t : Chain A B u)
      {p : Native} (s : Adj B.grid p) (P : Table B.graph p)
      (W : Int) (bl : B.table.h*p.stock≤W) (pr : P.h*B.grid.stock≤W) :
      Chain A (spliceBoard s B.table P W bl pr) (plus u (read P))
  | left {A B : Board} {u : Value} (t : Chain A B u)
      {p : Native} (s : Adj p B.grid) (P : Table B.graph p)
      (W : Int) (pl : P.h*B.grid.stock≤W) (br : B.table.h*p.stock≤W) :
      Chain A (spliceBoard s P B.table W pl br) (plus u (read P))

theorem outer_total {A B : Board} {u : Value} (p : Chain A B u) :
    Same B.total (plus A.total u) := by
  induction p with
  | self => exact (sum_zero A.total).symm
  | right t s P W bl pr ih =>
    rw [splice_total]
    exact same_trans (GaugeReplay.carryAdd ih rfl) (sum_assoc _ _ _)
  | left t s P W pl br ih =>
    rw [splice_total]
    exact same_trans (sum_comm _ _) (same_trans (GaugeReplay.carryAdd ih rfl) (sum_assoc _ _ _))

/-- All pads disappear after subtracting only their aggregate difference.
    The inner boards may live on different represented spans. -/
theorem corrected {A B X Y : Board} {u v receipt : Value}
    (p : Chain A X u) (q : Chain B Y v) (r : Trail X Y receipt) :
    Same (diffValue receipt (diffValue u v)) (diffValue A.total B.total) := by
  have h := same_trans (signed_total r) (carryDiff (outer_total p) (outer_total q))
  have e := same_trans h (diff_add A.total B.total u v)
  rw [formal_difference receipt]
  exact same_trans (GaugeReplay.carryAdd e rfl) (minus_add _ _)

theorem reference_independent {A B X Y U V : Board} {u v u' v' r r' : Value}
    (p : Chain A X u) (q : Chain B Y v) (h : Trail X Y r)
    (p' : Chain A U u') (q' : Chain B V v') (h' : Trail U V r') :
    Same (diffValue r (diffValue u v)) (diffValue r' (diffValue u' v')) :=
  same_trans (corrected p q h) (corrected p' q' h').symm

#print axioms outer_total
#print axioms corrected
#print axioms reference_independent
end LedgerPaddingChains
