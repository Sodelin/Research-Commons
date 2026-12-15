import LedgerPaddingRoute
set_option autoImplicit false
namespace LedgerPaddingRouteOps
open ModulusZone (Value)
open AdjacentSplice (Same plus same_trans)
open LedgerOverlayTrail (Board diffValue)
open LedgerOverlayCocycle (cross cross_law)
open LedgerPaddingCocycle (Receipt amount exact_amount)
open LedgerPaddingRoute (Route Evaluates sound complete checker_iff)
open JoinAudit (zero)
open SignedOrderCore PairArithmetic

def reverseReceipt {A B : Board} (r : Receipt A B) : Receipt B A where
  X := r.Y
  Y := r.X
  u := r.v
  v := r.u
  leftPad := r.rightPad
  rightPad := r.leftPad
  span := ⟨r.span.1.symm,r.span.2.symm⟩

/-- Keep the supplied pair receipts in order, even if the shared middle
    requires a new exact signed repair. -/
def concat {A B C D : Board} (r : Route A B) (s : Route C D) : Route A D :=
  match s with
  | .one p => .next r p
  | .next t p => .next (concat r t) p
termination_by structural s

/-- Reverse receipt order and reverse each actual pair comparison.
    This swaps native padding proofs; it does not rewrite a physical mesh. -/
def reverse {A B : Board} (r : Route A B) : Route B A :=
  match r with
  | .one p => .one (reverseReceipt p)
  | .next t p => concat (.one (reverseReceipt p)) (reverse t)
termination_by structural r

private theorem negate {x y : Value} (h : Same x y) :
    Same (OrientedCut.neg x) (OrientedCut.neg y) := by
  change (-x.v)*y.d=(-y.v)*x.d
  change x.v*y.d=y.v*x.d at h
  rw [timesComm (-x.v) y.d,timesComm (-y.v) x.d,timesNeg,timesNeg,
    timesComm y.d x.v,timesComm x.d y.v,h]

private theorem flip (x y : Value) : Same (diffValue y x) (OrientedCut.neg (diffValue x y)) := by
  change cross y x*(x.d*y.d)=(-cross x y)*(y.d*x.d)
  rw [cross,cross,diff,timesComm x.d y.d]

private theorem nneg (x : Value) :
    Same (OrientedCut.neg (OrientedCut.neg x)) x := by
  change (-(-x.v))*x.d=x.v*x.d
  rw [Int.neg_neg]

theorem reverse_iff {A B : Board} (r : Route A B) (v : Value) :
    Evaluates (reverse r) (OrientedCut.neg v) ↔ Evaluates r v := by
  constructor
  · intro h
    have e := negate (sound h)
    have f := (flip A.total B.total)
    exact complete r (same_trans (nneg v).symm
      (same_trans e (same_trans (negate f) (nneg _))))
  intro h
  exact complete (reverse r) (same_trans (negate (sound h)) (flip A.total B.total).symm)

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

theorem split_iff {A B C D : Board} (r : Route A B) (s : Route C D) (v : Value) :
    Evaluates (concat r s) v ↔
    ∃ x y z, Evaluates r x ∧ Same y (diffValue B.total C.total) ∧ Evaluates s z ∧
      Same v (plus (plus x y) z) := by
  have lit := same_trans (GaugeReplay.carryAdd (diff_comp A.total B.total C.total) rfl)
    (diff_comp A.total C.total D.total)
  constructor
  · intro h
    exact ⟨_,_,_,complete r rfl,rfl,complete s rfl,same_trans (sound h) lit.symm⟩
  rintro ⟨x,y,z,u,m,w,out⟩
  exact complete (concat r s) (same_trans out
    (same_trans (GaugeReplay.carryAdd (GaugeReplay.carryAdd (sound u) m) (sound w)) lit))

theorem erase_cycle {A B C : Board} (r : Route A B) (cycle : Route B B) (s : Route B C) (v : Value) :
    Evaluates (concat (concat r cycle) s) v ↔ Evaluates (concat r s) v :=
  (checker_iff _ _).trans (checker_iff _ _).symm

theorem cycle_zero {B : Board} (r : Route B B) (v : Value) :
    Evaluates r v ↔ Same v zero := by
  have h : Same (diffValue B.total B.total) zero := by
    change cross B.total B.total*1=0*(B.total.d*B.total.d)
    rw [cross,diag,zeroTimes,zeroTimes]
  exact (checker_iff r v).trans ⟨fun e=>same_trans e h,fun e=>same_trans e h.symm⟩

#print axioms reverse_iff
#print axioms split_iff
#print axioms erase_cycle
#print axioms cycle_zero
end LedgerPaddingRouteOps
