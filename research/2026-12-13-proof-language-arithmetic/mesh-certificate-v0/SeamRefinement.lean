import SeamLedger
set_option autoImplicit false
namespace SeamRefinement
open ModulusZone (Value)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open GlobalSeamJumps (Tree raw normalized positive_span adjusted)
open NormalizedSeamQuotients (offset)
open PiecewiseCheckedQuotient (piece)
open SeamLedger (ledger emit corrected validate)
open RawSeamCheck (sameBit_iff)
variable {a b c d : Value}

/-- A refinement uses the same primitive for both new children. No
    analytic continuity assumption is needed for this representation law. -/
inductive Refines : {a b : Value} → Tree a b → Tree a b → Prop
  | refl {a b : Value} (P : Tree a b) : Refines P P
  | split {a b c : Value} (P : Value → Value) (ac : lt a c) (ab : lt a b) (bc : lt b c) :
      Refines (.leaf P ac) (.join (.leaf P ab) (.leaf P bc))
  | rotate {a b c d : Value} (P : Tree a b) (Q : Tree b c) (R : Tree c d) :
      Refines (.join (.join P Q) R) (.join P (.join Q R))
  | join {a b c : Value} {P P' : Tree a b} {Q Q' : Tree b c} :
      Refines P P' → Refines Q Q' → Refines (.join P Q) (.join P' Q')
  | trans {a b : Value} {P Q R : Tree a b} : Refines P Q → Refines Q R → Refines P R

private theorem lappend {T : Type} (xs ys zs : List T) : (xs++ys)++zs=xs++(ys++zs) := by
  induction xs with
  | nil => exact rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

private theorem rotate_ledger (P : Tree a b) (Q : Tree b c) (R : Tree c d) :
    ledger (.join (.join P Q) R)=ledger (.join P (.join Q R)) := by
  change (ledger P++(emit b (offset (raw P) (raw Q) b)++ledger Q)) ++
      (emit c (offset (piece b (raw P) (raw Q)) (raw R) c)++ledger R) =
    ledger P++(emit b (offset (raw P) (piece c (raw Q) (raw R)) b)++
      (ledger Q++(emit c (offset (raw Q) (raw R) c)++ledger R)))
  have bc : b.v*c.d<c.v*b.d := positive_span Q
  unfold offset piece
  rw [if_neg (show ¬c.v*b.d<b.v*c.d from fun h=>noLt (weak bc) h),if_pos bc]
  rw [lappend,lappend]

private theorem zero_offset (P : Value → Value) (x : Value) :
    Same (offset P P x) (MovingWindow.atom 0) :=
  ZeroSeamCriterion.offset_zero.mpr rfl

theorem stable {P Q : Tree a b} (h : Refines P Q) :
    (∀ x, raw P x=raw Q x) ∧ ledger P=ledger Q := by
  induction h with
  | refl _ => exact ⟨fun _=>rfl,rfl⟩
  | @split a b c P ac ab bc =>
    constructor
    · intro x
      change P x=piece b P P x
      unfold piece
      by_cases e : x.v*b.d<b.v*x.d
      · rw [if_pos e]
      · rw [if_neg e]
    · change []=[]++(emit b (offset P P b)++[])
      unfold emit
      rw [if_pos ((sameBit_iff _ _).mpr (zero_offset P b))]
      exact rfl
  | rotate P Q R =>
    exact ⟨(RawSeamCheck.invariant (.rotate P Q R)).1,rotate_ledger P Q R⟩
  | @join a m b P P' Q Q' _ _ l r =>
    constructor
    · intro x
      change piece m (raw P) (raw Q) x=piece m (raw P') (raw Q') x
      unfold piece
      rw [l.1 x,r.1 x]
    · change ledger P++(emit m (offset (raw P) (raw Q) m)++ledger Q)=
        ledger P'++(emit m (offset (raw P') (raw Q') m)++ledger Q')
      unfold offset
      rw [l.2,r.2,l.1 m,r.1 m]
  | trans _ _ p q => exact ⟨fun x=>(p.1 x).trans (q.1 x),p.2.trans q.2⟩

theorem same_receipt {P Q : Tree a b} (h : Refines P Q) (es : List SeamLedger.Entry) :
    validate es (ledger P)=validate es (ledger Q) :=
  congrArg (validate es) (stable h).2

theorem same_reading {P Q : Tree a b} (h : Refines P Q) (es : List SeamLedger.Entry) (x y : Value) :
    corrected es (raw P) x y=corrected es (raw Q) x y := by
  unfold corrected CompletedPacket.increment
  rw [(stable h).1 x,(stable h).1 y]

theorem normalized_span {P Q : Tree a b} (h : Refines P Q) (x y : Value) :
    Same (CompletedPacket.increment (normalized P) x y) (CompletedPacket.increment (normalized Q) x y) := by
  have e : corrected (ledger P) (raw P) x y=corrected (ledger Q) (raw Q) x y := by
    rw [←(stable h).2]
    exact same_reading h _ x y
  exact same_trans (GlobalSeamJumps.interval_identity P x y) (same_trans
    (SeamLedger.corrected_exact P x y).symm (same_trans
      (e ▸ SeamLedger.corrected_exact Q x y) (GlobalSeamJumps.interval_identity Q x y).symm))

#print axioms stable
#print axioms same_receipt
#print axioms same_reading
#print axioms normalized_span
end SeamRefinement
