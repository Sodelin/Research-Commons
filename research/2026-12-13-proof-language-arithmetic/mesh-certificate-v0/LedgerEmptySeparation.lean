import LedgerMovingRepair
set_option autoImplicit false
namespace LedgerEmptySeparation
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (Adj Sat joined ends Same)
open ArbitraryTag (Table)
open LedgerOverlayTrail (Board)
open LedgerPaddingChains (Chain)
open LedgerPaddingTransport (spliceBoard)
open LedgerPaddingCocycle (Receipt)
open LedgerOverlayCocycle (span_compose)
open LedgerPaddingRebase (Checked)
open LedgerPaddingEquiv (eqv_refl)
open JoinAudit (zero)
open SignedOrderCore PairArithmetic

def Empty (G : Value → Value → Prop) := ∀ x y, G x y → False

private theorem empty_sat {G : Value → Value → Prop} (h : Empty G) : Empty (Sat G) := by
  rintro x y ⟨u,v,e,_,_⟩
  exact h u v e

theorem no_cells {G : Value → Value → Prop} {p : Native} (A : Table G p) (h : Empty G) :
    p.last=0 := by
  by_cases k : p.last=0
  · exact k
  exact False.elim (h _ _ (A.valid 0 (Nat.pos_of_ne_zero k)))

private theorem symm_span {p q : Native} (s : SameInterval p q) : SameInterval q p :=
  ⟨s.1.symm,s.2.symm⟩

private theorem right_empty {p q : Native} (s : Adj p q) (e : q.last=0) :
    SameInterval p (joined s) := by
  constructor
  · change p.node 0*(p.stock*q.stock)=(joined s).node 0*p.stock
    rw [(ends s).1,slide,timesComm q.stock p.stock]
  change p.node p.last*(p.stock*q.stock)=(joined s).node (joined s).last*p.stock
  rw [(ends s).2,e,slide,timesComm p.stock q.stock,←slide,s,slide]

private theorem left_empty {p q : Native} (s : Adj p q) (e : p.last=0) :
    SameInterval q (joined s) := by
  constructor
  · change q.node 0*(p.stock*q.stock)=(joined s).node 0*q.stock
    rw [(ends s).1,←slide,←s,e]
  change q.node q.last*(p.stock*q.stock)=(joined s).node (joined s).last*q.stock
  rw [(ends s).2,slide]

theorem fixed_empty {A B : Board} {u : Value} (h : Chain A B u) (e : Empty A.graph) :
    Empty B.graph ∧ SameInterval A.grid B.grid := by
  induction h with
  | self => exact ⟨e,⟨rfl,rfl⟩⟩
  | right r s P W bl pr ih =>
    exact ⟨empty_sat ih.1,span_compose ih.2 (right_empty s (no_cells P ih.1))⟩
  | left r s P W pl br ih =>
    exact ⟨empty_sat ih.1,span_compose ih.2 (left_empty s (no_cells P ih.1))⟩

theorem empty_receipt_iff {A B : Board} (p : Empty A.graph) (q : Empty B.graph) :
    Nonempty (Receipt A B) ↔ SameInterval A.grid B.grid := by
  constructor
  · rintro ⟨r⟩
    exact span_compose (fixed_empty r.leftPad p).2
      (span_compose r.span (symm_span (fixed_empty r.rightPad q).2))
  intro s
  exact ⟨⟨A,B,zero,zero,Chain.self A,Chain.self B,s⟩⟩

/-- A chain restricted to genuine empty-graph boards cannot manufacture
    a missing spatial bridge by switching to a populated graph midway. -/
inductive EmptyWalk : Board → Board → Prop where
  | same (A : Board) : EmptyWalk A A
  | next {A B C : Board} (p : EmptyWalk A B) (r : Receipt B C)
      (b : Empty B.graph) (c : Empty C.graph) : EmptyWalk A C

theorem empty_walk_fixed {A B : Board} (r : EmptyWalk A B) : SameInterval A.grid B.grid := by
  induction r with
  | same => exact ⟨rfl,rfl⟩
  | next _ r b c ih => exact span_compose ih ((empty_receipt_iff b c).mp ⟨r⟩)

namespace Fixture
def point (v : Int) : Native :=
  ⟨1,positive 0,0,fun _=>v,fun i h=>False.elim ((Nat.not_lt_zero i) h)⟩
def dormant (v : Int) : Board :=
  ⟨fun _ _=>False,point v,
   ⟨1,positive 0,0,fun _=>v,fun _=>0,
    fun i h=>False.elim ((Nat.not_lt_zero i) h),
    fun i h=>False.elim ((Nat.not_lt_zero i) h),
    fun i h=>False.elim ((Nat.not_lt_zero i) h)⟩⟩
private theorem dormant_empty (v : Int) : Empty (dormant v).graph :=
  fun _ _ h=>h

theorem separation :
    Checked (dormant 0) (dormant 0) zero ∧ Checked (dormant 1) (dormant 1) zero ∧
    Same (dormant 0).total (dormant 1).total ∧
    ¬Nonempty (Receipt (dormant 0) (dormant 1)) ∧
    ¬EmptyWalk (dormant 0) (dormant 1) := by
  have distinct : ¬SameInterval (dormant 0).grid (dormant 1).grid :=
    fun e=>(show (0:Int)≠1 from by decide) e.1
  exact ⟨eqv_refl _,eqv_refl _,rfl,fun e=>distinct
    ((empty_receipt_iff (dormant_empty 0) (dormant_empty 1)).mp e),
    fun e=>distinct (empty_walk_fixed e)⟩

#print axioms separation
end Fixture
#print axioms no_cells
#print axioms fixed_empty
#print axioms empty_receipt_iff
#print axioms empty_walk_fixed
end LedgerEmptySeparation
