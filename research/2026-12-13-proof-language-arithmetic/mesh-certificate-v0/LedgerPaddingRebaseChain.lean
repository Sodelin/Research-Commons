import LedgerPaddingRebase
set_option autoImplicit false
namespace LedgerPaddingRebaseChain
open ModulusZone (Value)
open AdjacentSplice (Same plus same_trans)
open LedgerOverlayTrail (Board diffValue)
open LedgerPaddingRoute (complete)
open LedgerPaddingRouteOps (concat reverse)
open LedgerPaddingEquiv (linked_concat linked_reverse eqv_refl)
open LedgerPaddingRebase (Checked rowTest row_sound join)
open JoinAudit (zero)

inductive Path : Board → Board → Type where
  | stay (R : Board) : Path R R
  | extend {R S T : Board} (p : Path R S) (delta : Value) (h : Checked S T delta) : Path R T

def total {R S : Board} (p : Path R S) : Value :=
  match p with
  | .stay _ => zero
  | .extend q d _ => plus (total q) d
termination_by structural p

theorem total_checked {R S : Board} (p : Path R S) : Checked R S (total p) := by
  induction p with
  | stay => exact eqv_refl R
  | extend p d e ih => exact join ih e

/-- Each finite-stage row is a relation. Staying put even allows a
    different spelling of the same rational. -/
inductive Replay : {R S : Board} → Path R S → Value → Value → Prop where
  | stay {R : Board} {x y : Value} (e : Same x y) : Replay (.stay R) x y
  | next {R S T : Board} {p : Path R S} {d : Value} {e : Checked S T d} {x z y : Value}
      (h : Replay p x z) (ok : rowTest d z y=true) : Replay (.extend p d e) x y

private theorem carry {R S : Board} {x y : Value} (e : Same x y) (h : Checked R S x) :
    Checked R S y := by
  obtain ⟨r,k,p⟩ := h
  exact ⟨r,k,complete r (same_trans e.symm (LedgerPaddingRoute.sound p))⟩

theorem replay_sound {R S X : Board} {p : Path R S} {x y : Value}
    (h : Replay p x y) (checked : Checked R X x) : Checked S X y := by
  induction h with
  | stay e => exact carry e checked
  | next h ok ih => exact (row_sound (by assumption) (ih checked)).mp ok

private theorem exists_row {R S X : Board} {d x : Value} (rs : Checked R S d) (rx : Checked R X x) :
    ∃ y, Checked S X y := by
  obtain ⟨p,pl,_⟩ := rs
  obtain ⟨q,ql,_⟩ := rx
  let r := concat (reverse p) q
  exact ⟨diffValue S.total X.total,r,linked_concat (linked_reverse pl) ql,complete r rfl⟩

theorem replay_complete {R S X : Board} (p : Path R S) {x y : Value}
    (root : Checked R X x) (out : Checked S X y) : Replay p x y := by
  induction p generalizing y with
  | stay =>
    obtain ⟨_,_,e⟩ := root
    obtain ⟨_,_,h⟩ := out
    exact .stay (same_trans (LedgerPaddingRoute.sound e) (LedgerPaddingRoute.sound h).symm)
  | extend p d h ih =>
    obtain ⟨z,w⟩ := exists_row (total_checked p) root
    exact .next (ih w) ((row_sound h w).mpr out)

/-- One aggregate equality is exactly equivalent to existence of a full
    replay, for every encoded path and every rooted input row. -/
theorem collapse {R S X : Board} (p : Path R S) {x y : Value} (h : Checked R X x) :
    Replay p x y ↔ rowTest (total p) x y=true :=
  ⟨fun e=>(row_sound (total_checked p) h).mpr (replay_sound e h),
    fun e=>replay_complete p h ((row_sound (total_checked p) h).mp e)⟩

theorem path_independent {R S X : Board} (p q : Path R S) {x y : Value} (h : Checked R X x) :
    Replay p x y ↔ Replay q x y :=
  ⟨fun e=>replay_complete q h (replay_sound e h),
    fun e=>replay_complete p h (replay_sound e h)⟩

theorem simultaneous {R S : Board} (p : Path R S) {Rows : Board → Value → Prop}
    (source : ∀ X x, Rows X x → Checked R X x) :
    ∀ X y, (∃ x, Rows X x ∧ Replay p x y) ↔ (∃ x, Rows X x) ∧ Checked S X y := by
  intro X y
  exact ⟨fun ⟨x, h, e⟩ => ⟨⟨x,h⟩,replay_sound e (source X x h)⟩,
    fun ⟨⟨x,h⟩,e⟩ => ⟨x,h,replay_complete p (source X x h) e⟩⟩

#print axioms total_checked
#print axioms replay_sound
#print axioms replay_complete
#print axioms collapse
#print axioms path_independent
#print axioms simultaneous
end LedgerPaddingRebaseChain
