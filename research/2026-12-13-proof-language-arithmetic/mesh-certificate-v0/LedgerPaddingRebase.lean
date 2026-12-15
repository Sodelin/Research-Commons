import LedgerPaddingOrder
import SpikeDirected
set_option autoImplicit false
namespace LedgerPaddingRebase
open ModulusZone (Value)
open AdjacentSplice (Same plus same_trans)
open LedgerOverlayTrail (Board diffValue)
open LedgerPaddingRoute (Route Evaluates sound complete)
open LedgerPaddingRouteOps (concat reverse)
open LedgerPaddingEquiv (Linked linked_concat linked_reverse)
open SignedOrderCore PairArithmetic
open JoinAudit (zero)

def Checked (A B : Board) (v : Value) :=
  ∃ p : Route A B, Linked p ∧ Evaluates p v

private theorem cancel {x y z : Value} (h : Same (plus x y) (plus x z)) : Same y z := by
  have e := GaugeReplay.carryAdd h (show Same (OrientedCut.neg x) (OrientedCut.neg x) from rfl)
  exact same_trans (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel x y).symm
    (same_trans e (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel x z))

private theorem quiet (x : Value) : Same zero (diffValue x x) := by
  change 0*(x.d*x.d)=(x.v*x.d-x.v*x.d)*1
  rw [zeroTimes,diag,zeroTimes]

private theorem joined_same {A B C : Board} {p : Route A B} {q : Route B C}
    {u v : Value} (e : Evaluates p u) (f : Evaluates q v) :
    Evaluates (concat p q) (plus u v) := by
  apply (LedgerPaddingRouteOps.split_iff p q _).mpr
  have inter : Same (plus u v) (plus (plus u zero) v) := by
    apply GaugeReplay.carryAdd _ rfl
    change u.v*(u.d*1)=(u.v*1+0*u.d)*u.d
    rw [zeroTimes,Int.add_zero,timesComm u.d 1,Int.one_mul,timesComm u.v 1,Int.one_mul]
  exact ⟨u,zero,v,e,quiet B.total,f,inter⟩

theorem join {A B C : Board} {u v : Value} (p : Checked A B u) (q : Checked B C v) :
    Checked A C (plus u v) := by
  obtain ⟨r,rh,ru⟩ := p
  obtain ⟨s,sh,sv⟩ := q
  exact ⟨concat r s,linked_concat rh sh,joined_same ru sv⟩

theorem rebase {R S X : Board} {d x y : Value} (rs : Checked R S d) (rx : Checked R X x) :
    Checked S X y ↔ Same (plus d y) x := by
  constructor
  · intro sy
    obtain ⟨_,_,h⟩ := join rs sy
    obtain ⟨_,_,g⟩ := rx
    exact same_trans (sound h) (sound g).symm
  intro h
  obtain ⟨p,pl,pd⟩ := rs
  obtain ⟨q,ql,qx⟩ := rx
  let r := concat (reverse p) q
  have rl : Linked r := linked_concat (linked_reverse pl) ql
  let v := diffValue S.total X.total
  have t : Evaluates r v := complete r rfl
  have e := same_trans (sound (joined_same pd t)) (sound qx).symm
  have hv := cancel (same_trans h e.symm)
  exact ⟨r,rl,complete r hv⟩

/-- Only the rational row equality is tested. The two preexisting rooted
    receipt families supply all linked geometry, independently per query. -/
def rowTest (d x y : Value) : Bool :=
  decide ((plus d y).v*x.d=x.v*(plus d y).d)

theorem row_sound {R S X : Board} {d x y : Value} (rs : Checked R S d) (rx : Checked R X x) :
    rowTest d x y=true ↔ Checked S X y := by
  change decide ((plus d y).v*x.d=x.v*(plus d y).d)=true ↔ _
  exact ⟨fun h=>(rebase rs rx).mpr (show (plus d y).v*x.d=x.v*(plus d y).d from of_decide_eq_true h),
    fun h=>decide_eq_true (show (plus d y).v*x.d=x.v*(plus d y).d from (rebase rs rx).mp h)⟩

/-- A relational roster, not a map assigning each board a preferred stock.
    Arbitrarily many rows can be rebased with one reference transfer; no
    dependent choice or simultaneous path object. -/
theorem simultaneous {R S : Board} {d : Value} {Rows : Board → Value → Prop}
    (rs : Checked R S d) (source : ∀ X x, Rows X x → Checked R X x) :
    ∀ X y, (∃ x, Rows X x ∧ rowTest d x y=true) ↔
      (∃ x, Rows X x) ∧ Checked S X y := by
  intro X y
  exact ⟨fun ⟨x,h,e⟩=>⟨⟨x,h⟩,(row_sound rs (source X x h)).mp e⟩,
    fun ⟨⟨x,h⟩,e⟩=>⟨x,h,(row_sound rs (source X x h)).mpr e⟩⟩

theorem uniqueness {R S X : Board} {d x y z : Value} (rs : Checked R S d) (rx : Checked R X x)
    (a : rowTest d x y=true) (b : rowTest d x z=true) : Same y z := by
  have p := (rebase rs rx).mp ((row_sound rs rx).mp a)
  have q := (rebase rs rx).mp ((row_sound rs rx).mp b)
  exact cancel (same_trans p q.symm)

#print axioms join
#print axioms rebase
#print axioms row_sound
#print axioms simultaneous
#print axioms uniqueness
end LedgerPaddingRebase
