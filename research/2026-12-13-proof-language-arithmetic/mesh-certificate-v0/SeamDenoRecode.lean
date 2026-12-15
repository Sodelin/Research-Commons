import SeamRefinement
set_option autoImplicit false
namespace SeamDenoRecode
open ModulusZone (Value)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open GlobalSeamJumps (Tree raw normalized)
open NormalizedSeamQuotients (offset)
open PiecewiseCheckedQuotient (piece)
open SeamLedger (ledger emit Matches corrected prefix_preserved)
open RawSeamCheck (sameBit sameBit_iff)
open MovingWindow (atom)
open CompletedPacket (increment)
variable {a b c : Value}

private theorem app {es fs gs hs : List SeamLedger.Entry} (h : Matches es fs)
    (k : Matches gs hs) : Matches (es++gs) (fs++hs) := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => exact k
    | cons _ _ => exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim h
    | cons f fs => exact ⟨h.1,h.2.1,ih h.2.2⟩

private theorem emit_recode (s d e : Value) (q : Same d e) :
    Matches (emit s d) (emit s e) := by
  unfold emit
  by_cases p : sameBit d (atom 0)=true
  · rw [if_pos p,if_pos ((sameBit_iff _ _).mpr (same_trans q.symm ((sameBit_iff _ _).mp p)))]
    exact True.intro
  · rw [if_neg p,if_neg (fun z=>p ((sameBit_iff _ _).mpr (same_trans q ((sameBit_iff _ _).mp z))))]
    exact ⟨rfl,q,True.intro⟩

/-- Arbitrary independent leaf recodings and arbitrary compatible recoded splits. -/
inductive Recode : {a b : Value} → Tree a b → Tree a b → Prop
  | leaf {a b : Value} {P Q : Value → Value} (h : lt a b) :
      (∀ x, Same (P x) (Q x)) → Recode (.leaf P h) (.leaf Q h)
  | split {a b c : Value} {P Q R : Value → Value} (ac : lt a c) (ab : lt a b) (bc : lt b c) :
      (∀ x, Same (P x) (Q x)) → (∀ x, Same (P x) (R x)) →
      Recode (.leaf P ac) (.join (.leaf Q ab) (.leaf R bc))
  | join {a b c : Value} {P Q : Tree a b} {R S : Tree b c} :
      Recode P Q → Recode R S → Recode (.join P R) (.join Q S)

theorem stable {P Q : Tree a b} (h : Recode P Q) :
    (∀ x, Same (raw P x) (raw Q x)) ∧ Matches (ledger P) (ledger Q) := by
  induction h with
  | leaf _ h => exact ⟨h,True.intro⟩
  | @split a b c P Q R ac ab bc l r =>
    constructor
    · intro x
      change Same (P x) (piece b Q R x)
      unfold piece
      by_cases t : x.v*b.d<b.v*x.d
      · rw [if_pos t];exact l x
      · rw [if_neg t];exact r x
    · change Matches [] ([]++(emit b (offset Q R b)++[]))
      have n : Same (offset Q R b) (atom 0) := (ZeroSeamCriterion.offset_zero).mpr (same_trans (l b).symm (r b))
      unfold emit
      rw [if_pos ((sameBit_iff _ _).mpr n)]
      exact True.intro
  | @join a b c P Q R S _ _ u v =>
    constructor
    · intro x
      change Same (piece b (raw P) (raw R) x) (piece b (raw Q) (raw S) x)
      unfold piece
      by_cases t : x.v*b.d<b.v*x.d
      · rw [if_pos t,if_pos t];exact u.1 x
      · rw [if_neg t,if_neg t];exact v.1 x
    · exact app u.2 (app (emit_recode b _ _ (GaugeReplay.carryAdd
        (u.1 b) (WindowPacket.neg_same (v.1 b)))) v.2)

theorem values {P Q : Tree a b} (h : Recode P Q) (x y : Value) :
    Same (corrected (ledger P) (raw P) x y) (corrected (ledger Q) (raw Q) x y) := by
  obtain ⟨r,l⟩ := stable h
  exact GaugeReplay.carryAdd (GaugeReplay.carryAdd (r y) (WindowPacket.neg_same (r x)))
    (GaugeReplay.carryAdd (prefix_preserved l y) (WindowPacket.neg_same (prefix_preserved l x)))

theorem normalized_span {P Q : Tree a b} (h : Recode P Q) (x y : Value) :
    Same (increment (normalized P) x y) (increment (normalized Q) x y) :=
  same_trans (GlobalSeamJumps.interval_identity P x y) (same_trans
    (SeamLedger.corrected_exact P x y).symm (same_trans (values h x y)
      (same_trans (SeamLedger.corrected_exact Q x y) (GlobalSeamJumps.interval_identity Q x y).symm)))

#print axioms stable
#print axioms values
#print axioms normalized_span
end SeamDenoRecode
