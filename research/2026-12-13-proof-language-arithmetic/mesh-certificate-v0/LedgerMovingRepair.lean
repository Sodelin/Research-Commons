import LedgerMovingCompose
set_option autoImplicit false
namespace LedgerMovingRepair
open ModulusZone (Value)
open AdjacentSplice (Same plus)
open LedgerOverlayTrail (Board diffValue)
open LedgerPaddingRebase (join)
open LedgerPanelMoving (Entry Readout LateReceipt)
open LedgerMovingCompose (near_sum)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic

structure Frame where
  A : Board
  B : Board
  B' : Board
  C : Board
  u : Value
  m : Value
  v : Value

def left (f : Frame) : Entry := ⟨⟨f.A,f.B⟩,f.u⟩
def middle (f : Frame) : Entry := ⟨⟨f.B,f.B'⟩,f.m⟩
def right (f : Frame) : Entry := ⟨⟨f.B',f.C⟩,f.v⟩
def combined (f : Frame) : Entry := ⟨⟨f.A,f.C⟩,plus (plus f.u f.m) f.v⟩
def omitted (f : Frame) : Entry := ⟨⟨f.A,f.C⟩,plus f.u f.v⟩

abbrev Frames := Nat → Frame → Prop
def view (P : Frames) (project : Frame → Entry) : Readout :=
  fun n e => ∃ f, P n f ∧ e=project f

/-- Middle geometry need not be identified. It has its own genuine linked
    receipt and its own eventual accuracy cutoff. -/
theorem repair {P : Frames} (h : LateReceipt (view P left))
    (j : LateReceipt (view P middle)) (g : LateReceipt (view P right)) :
    LateReceipt (view P combined) := by
  intro k kp
  have tk := mulPos (positive 1) kp
  have fk := mulPos (positive 1) tk
  obtain ⟨a,af⟩ := h _ fk
  obtain ⟨b,bf⟩ := j _ fk
  obtain ⟨c,cf⟩ := g _ tk
  refine ⟨a+b+c,?_⟩
  rintro i ii t ⟨f,p,rfl⟩
  have ab := Nat.le_trans (Nat.le_add_right (a+b) c) ii
  obtain ⟨u,al,an⟩ := af i (Nat.le_trans (Nat.le_add_right a b) ab) (left f) ⟨f,p,rfl⟩
  obtain ⟨m,bl,bn⟩ := bf i (Nat.le_trans (Nat.le_add_left b a) ab) (middle f) ⟨f,p,rfl⟩
  obtain ⟨v,cl,cn⟩ := cf i (Nat.le_trans (Nat.le_add_left c (a+b)) ii) (right f) ⟨f,p,rfl⟩
  exact ⟨plus (plus u m) v,join (join al bl) cl,near_sum (near_sum an bn) cn⟩

namespace Fixture
open LedgerPanelMoving.Fixture (board)
open LedgerPaddingRoute (Route Evaluates complete sound)
open LedgerPaddingChains (Chain)
open MovingWindow (atom)
def frame : Frame := ⟨board 0,board 0,board 1,board 1,atom 0,atom (-1),atom 0⟩
def samples : Frames := fun _ f => f=frame

private def link (a b : Int) : LedgerPaddingCocycle.Receipt (board a) (board b) :=
  ⟨board a,board b,JoinAudit.zero,JoinAudit.zero,Chain.self _,Chain.self _,⟨rfl,rfl⟩⟩

private theorem nearSame {x y : Value} {k : Int} (kp : 0<k) (e : Same x y) : Near k x y := by
  exact ⟨fun h => noLt (e ▸ refl _) (RelationalTail.pos kp h),
    fun h => noLt (e.symm ▸ refl _) (RelationalTail.pos kp h)⟩

private theorem leftOK : LateReceipt (view samples left) := by
  intro k kp
  refine ⟨0,?_⟩
  rintro i h t ⟨f,rfl,rfl⟩
  let r := Route.one (link 0 0)
  exact ⟨_,⟨r,.one _,complete r rfl⟩,nearSame kp rfl⟩

private theorem midOK : LateReceipt (view samples middle) := by
  intro k kp
  refine ⟨0,?_⟩
  rintro i h t ⟨f,rfl,rfl⟩
  let r := Route.one (link 0 1)
  exact ⟨_,⟨r,.one _,complete r rfl⟩,nearSame kp rfl⟩

private theorem rightOK : LateReceipt (view samples right) := by
  intro k kp
  refine ⟨0,?_⟩
  rintro i h t ⟨f,rfl,rfl⟩
  let r := Route.one (link 1 1)
  exact ⟨_,⟨r,.one _,complete r rfl⟩,nearSame kp rfl⟩

theorem needed :
    LateReceipt (view samples left) ∧ LateReceipt (view samples right) ∧
    LateReceipt (view samples combined) ∧ ¬LateReceipt (view samples omitted) := by
  refine ⟨leftOK,rightOK,repair leftOK midOK rightOK,?_⟩
  intro h
  obtain ⟨n,all⟩ := h 1 (positive 0)
  obtain ⟨z,⟨r,linked,ev⟩,small⟩ := all n (Nat.le_refl _) (omitted frame) ⟨frame,rfl,rfl⟩
  have q := sound ev
  have t : RelationalTail.Sep 1 (diffValue (board 0).total (board 1).total) (omitted frame).shift := by
    change (4:Int)≤4
    exact refl _
  exact small.1 (GaugeReplay.carrySep q.symm rfl t)

#print axioms needed
end Fixture

#print axioms repair
end LedgerMovingRepair
