import LedgerPaddingChains
set_option autoImplicit false
namespace LedgerPaddingCanonical
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (Adj Same joined ends plus)
open LedgerPaddingChains (Chain corrected)
open LedgerOverlayTrail (Board Trail edge diffValue)
open LedgerPaddingTransport (spliceBoard)
open WindowAddition (left right)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open JoinAudit (zero)

def canonical (X Y : Board) (s : SameInterval X.grid Y.grid) :=
  plus zero (edge X Y s)

theorem accepted (X Y : Board) (s : SameInterval X.grid Y.grid) :
    Trail X Y (canonical X Y s) :=
  Trail.extend (Trail.refl X) Y s

theorem correction {A B X Y : Board} {u v : Value}
    (p : Chain A X u) (q : Chain B Y v) (s : SameInterval X.grid Y.grid) :
    Same (diffValue (canonical X Y s) (diffValue u v)) (diffValue A.total B.total) :=
  corrected p q (accepted X Y s)

private theorem le_refl (x : Value) : le x x := refl _
private theorem le_trans {x y z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

private theorem ordered (p : Native) : le (left p) (right p) := by
  have u (i : Nat) (e : i≤p.last) : p.node 0≤p.node i := by
    induction i with
    | zero => exact refl _
    | succ i ih => exact tri (ih (Nat.le_of_lt e)) (p.ordered i e)
  exact rightScale p.stockPos (u _ (Nat.le_refl _))

private theorem aliases {p q : Native} (s : Adj p q) :
    Same (left (joined s)) (left p) ∧ Same (right (joined s)) (right q) := by
  constructor
  · change (joined s).node 0*p.stock=p.node 0*(p.stock*q.stock)
    rw [(ends s).1,slide,timesComm q.stock p.stock]
  change (joined s).node (joined s).last*q.stock=q.node q.last*(p.stock*q.stock)
  rw [(ends s).2,slide]

/-- Honest splice chains can only enlarge their represented spans. -/
theorem contains {A B : Board} {u : Value} (p : Chain A B u) :
    le (left B.grid) (left A.grid) ∧ le (right A.grid) (right B.grid) := by
  induction p with
  | self => exact ⟨le_refl _,le_refl _⟩
  | right t s P W bl pr ih =>
    obtain ⟨l,r⟩ := aliases s
    have turn : Same (right _) (left _) := s
    exact ⟨GaugeReplay.carryLe l.symm rfl ih.1,
      le_trans ih.2 (GaugeReplay.carryLe turn.symm r.symm (ordered _))⟩
  | left t s P W pl br ih =>
    obtain ⟨l,r⟩ := aliases s
    have turn : Same (right _) (left _) := s
    exact ⟨le_trans (GaugeReplay.carryLe l.symm turn (ordered _)) ih.1,
      GaugeReplay.carryLe rfl r.symm ih.2⟩

theorem common_outer {A B X Y : Board} {u v : Value}
    (p : Chain A X u) (q : Chain B Y v) (s : SameInterval X.grid Y.grid) :
    (le (left X.grid) (left A.grid) ∧ le (right A.grid) (right X.grid)) ∧
    (le (left X.grid) (left B.grid) ∧ le (right B.grid) (right X.grid)) ∧
    Same (diffValue (canonical X Y s) (diffValue u v)) (diffValue A.total B.total) := by
  obtain ⟨a,b⟩ := contains q
  have l : Same (left Y.grid) (left X.grid) := s.1.symm
  have r : Same (right Y.grid) (right X.grid) := s.2.symm
  exact ⟨contains p,⟨GaugeReplay.carryLe l rfl a,GaugeReplay.carryLe rfl r b⟩,correction p q s⟩

#print axioms accepted
#print axioms correction
#print axioms contains
#print axioms common_outer
end LedgerPaddingCanonical
