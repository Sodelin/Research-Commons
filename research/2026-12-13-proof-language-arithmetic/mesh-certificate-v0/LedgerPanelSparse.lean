import LedgerPaddingRebaseChain
import SpikeDirected
set_option autoImplicit false
namespace LedgerPanelSparse
open ModulusZone (Value)
open AdjacentSplice (Same plus same_trans)
open LedgerOverlayTrail (Board diffValue)
open LedgerPaddingRoute (complete sound)
open LedgerPaddingRouteOps (reverse reverse_iff)
open LedgerPaddingEquiv (Linked linked_reverse eqv_refl)
open LedgerPaddingRebase (Checked join)
open LedgerOverlayCocycle (cross cross_law)
open JoinAudit (zero)
open SignedOrderCore PairArithmetic

/-- A pair of corresponding observations from independent native systems. -/
structure Row where
  left : Board
  right : Board

def L (p q : Row) := diffValue p.left.total q.left.total
def R (p q : Row) := diffValue p.right.total q.right.total
def gapOf (p : Row) := diffValue p.left.total p.right.total

def Aligned (p q : Row) := ∃ u, Checked p.left q.left u ∧ Checked p.right q.right u

def Support (p q : Row) :=
  (∃ u, Checked p.left q.left u) ∧ (∃ v, Checked p.right q.right v)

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

private theorem commute (x y : Value) : Same (plus x y) (plus y x) := by
  change (x.v*y.d+y.v*x.d)*(y.d*x.d)=(y.v*x.d+x.v*y.d)*(x.d*y.d)
  rw [comm (x.v*y.d),timesComm y.d x.d]

private theorem cancel {x y z : Value} (h : Same (plus x y) (plus x z)) : Same y z := by
  have e := GaugeReplay.carryAdd h (show Same (OrientedCut.neg x) (OrientedCut.neg x) from rfl)
  exact same_trans (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel x y).symm
    (same_trans e (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel x z))

/-- The two systems' contrasts match iff their local offsets match.
    Neither direction selects a reference row or encodes absolute values. -/
theorem contrast_iff (p q : Row) : Same (L p q) (R p q) ↔ Same (gapOf p) (gapOf q) := by
  have square : Same (plus (L p q) (gapOf q)) (plus (gapOf p) (R p q)) :=
    same_trans (diff_comp p.left.total q.left.total q.right.total)
      (diff_comp p.left.total p.right.total q.right.total).symm
  constructor
  · intro h
    have e := same_trans (GaugeReplay.carryAdd h.symm (show Same (gapOf q) (gapOf q) from rfl))
      (same_trans square (commute (gapOf p) (R p q)))
    exact (cancel e).symm
  intro h
  exact cancel (same_trans (commute (gapOf q) (L p q))
    (same_trans square (GaugeReplay.carryAdd h rfl)))

theorem aligned_iff {p q : Row} : Aligned p q ↔ Support p q ∧ Same (gapOf p) (gapOf q) := by
  constructor
  · rintro ⟨u,⟨l,ll,lu⟩,⟨r,rr,ru⟩⟩
    exact ⟨⟨⟨u,l,ll,lu⟩,⟨u,r,rr,ru⟩⟩,
      (contrast_iff p q).mp (same_trans (sound lu).symm (sound ru))⟩
  rintro ⟨⟨⟨u,l,ll,lu⟩,⟨v,r,rr,rv⟩⟩,e⟩
  exact ⟨u,⟨l,ll,lu⟩,⟨r,rr,complete r (same_trans (sound lu) ((contrast_iff p q).mpr e))⟩⟩

private theorem backward {A B : Board} {u : Value} (h : Checked A B u) :
    Checked B A (OrientedCut.neg u) := by
  obtain ⟨p,l,v⟩ := h
  exact ⟨reverse p,linked_reverse l,(reverse_iff p u).mpr v⟩

/-- A subgraph/forest can be supplied as a relation of accepted edges.
    A walk uses genuine connected rows, not fictitious reference boards. -/
inductive Walk (E : Row → Row → Prop) : Row → Row → Prop where
  | self (p : Row) : Walk E p p
  | next {p q r : Row} (h : Walk E p q) (edge : E q r) : Walk E p r
  | prev {p q r : Row} (h : Walk E p q) (edge : E r q) : Walk E p r

theorem recover {E : Row → Row → Prop} {p q : Row} (path : Walk E p q)
    (checked : ∀ l r, E l r → Aligned l r) :
    Aligned p q := by
  induction path with
  | self => exact ⟨zero,eqv_refl p.left,eqv_refl p.right⟩
  | next h e ih =>
    obtain ⟨u,l,r⟩ := ih
    obtain ⟨v,a,b⟩ := checked _ _ e
    exact ⟨plus u v,join l a,join r b⟩
  | prev h e ih =>
    obtain ⟨u,l,r⟩ := ih
    obtain ⟨v,a,b⟩ := checked _ _ e
    exact ⟨plus u (OrientedCut.neg v),join l (backward a),join r (backward b)⟩

theorem conflicting_pair {E : Row → Row → Prop} {p q : Row} (path : Walk E p q)
    (bad : ¬Same (L p q) (R p q)) :
    ¬(∀ l r, E l r → Aligned l r) := by
  intro checks
  exact bad ((contrast_iff p q).mpr ((aligned_iff.mp (recover path checks)).2))

/-- A conflicting endpoint pair localizes to an actually supplied edge.
    The search branches on rational cross-products, never on reachability. -/
theorem locate_conflict {E : Row → Row → Prop} {p q : Row} (path : Walk E p q)
    (bad : ¬Same (L p q) (R p q)) :
    ∃ l r, E l r ∧ ¬Same (L l r) (R l r) := by
  have wrong : ¬Same (gapOf p) (gapOf q) := fun h=>bad ((contrast_iff p q).mpr h)
  clear bad
  induction path with
  | self => exact False.elim (wrong rfl)
  | @next q r walk e ih =>
    by_cases k : (gapOf p).v*(gapOf q).d=(gapOf q).v*(gapOf p).d
    · exact ⟨q,r,e,fun h=>wrong (same_trans k ((contrast_iff q r).mp h))⟩
    exact ih k
  | @prev q r walk e ih =>
    by_cases k : (gapOf p).v*(gapOf q).d=(gapOf q).v*(gapOf p).d
    · exact ⟨r,q,e,fun h=>wrong (same_trans k ((contrast_iff r q).mp h).symm)⟩
    exact ih k

#print axioms locate_conflict
#print axioms contrast_iff
#print axioms aligned_iff
#print axioms recover
#print axioms conflicting_pair
end LedgerPanelSparse
