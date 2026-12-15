import SignedSeamDiagnosis
set_option autoImplicit false
namespace SeamLedger
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open MovingWindow (atom)
open CompletedPacket (increment)
open GlobalSeamJumps (Tree raw total prefixSum adjusted Certified positive_span)
open NormalizedSeamQuotients (offset)
open RawSeamCheck (sameBit sameBit_iff)
open Spike.Stack (assoc symV transV)
variable {a b x y : Value}

abbrev Entry := Value × Value

def emit (s d : Value) : List Entry :=
  if sameBit d (atom 0)=true then [] else [(s,d)]

def ledger : {a b : Value} → Tree a b → List Entry
  | _,_,.leaf _ _ => []
  | _,_,@Tree.join _ m _ L R =>
    ledger L ++ (emit m (offset (raw L) (raw R) m) ++ ledger R)

def fold (read : Entry → Value) : List Entry → Value
  | [] => atom 0
  | e::es => add (read e) (fold read es)

def upTo (x : Value) (e : Entry) : Value :=
  if x.v*e.1.d<e.1.v*x.d then atom 0 else e.2

def prefixRead (es : List Entry) (x : Value) : Value := fold (upTo x) es
def correction (es : List Entry) (x y : Value) := increment (prefixRead es) x y
def corrected (es : List Entry) (P : Value → Value) (x y : Value) :=
  add (increment P x y) (correction es x y)

private theorem neutral (v : Value) : Same (add v (atom 0)) v := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [zeroTimes,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm v.d 1,Int.one_mul]

private theorem append (read : Entry → Value) (es fs : List Entry) :
    Same (fold read (es++fs)) (add (fold read es) (fold read fs)) := by
  induction es with
  | nil =>
    change Same (fold read fs) (add (atom 0) (fold read fs))
    rw [symV (atom 0)]
    exact (neutral _).symm
  | cons e es ih =>
    change Same (add (read e) (fold read (es++fs))) (add (add (read e) (fold read es)) (fold read fs))
    rw [assoc]
    exact GaugeReplay.carryAdd rfl ih

private theorem fold_congr {f g : Entry → Value} (es : List Entry)
    (h : ∀ e, e∈es → Same (f e) (g e)) : Same (fold f es) (fold g es) := by
  induction es with
  | nil => exact rfl
  | cons e es ih => exact GaugeReplay.carryAdd (h e (.head _)) (ih (fun q m=>h q (.tail _ m)))

private theorem mem_split {z : Entry} (u v : List Entry) (h : z∈u++v) : z∈u ∨ z∈v := by
  induction u with
  | nil => exact .inr h
  | cons _ _ ih =>
    cases h with
    | head _ => exact .inl (.head _)
    | tail _ h => exact (ih h).imp_left (List.Mem.tail _)

private theorem emitted {s d : Value} {e : Entry} (h : e∈emit s d) :
    e=(s,d) ∧ ¬Same d (atom 0) := by
  unfold emit at h
  by_cases q : sameBit d (atom 0)=true
  · rw [if_pos q] at h
    exact nomatch h
  · rw [if_neg q] at h
    cases h with
    | head _ => exact ⟨rfl,fun f=>q ((sameBit_iff _ _).mpr f)⟩
    | tail _ p => exact nomatch p

theorem ledger_entries (p : Tree a b) {e : Entry} (h : e∈ledger p) :
    lt a e.1 ∧ lt e.1 b ∧ ¬Same e.2 (atom 0) := by
  induction p with
  | leaf _ _ => exact nomatch h
  | @join a m b L R l r =>
    cases mem_split (ledger L) _ h with
    | inl h =>
      obtain ⟨al,lm,n⟩ := l h
      exact ⟨al,TubePatch.smaller lm (weak (positive_span R)),n⟩
    | inr h =>
      cases mem_split (emit m (offset (raw L) (raw R) m)) _ h with
      | inl v =>
        obtain ⟨rfl,q⟩ := emitted v
        exact ⟨positive_span L,positive_span R,q⟩
      | inr v =>
        obtain ⟨mr,rb,n⟩ := r v
        exact ⟨TubePatch.larger (weak (positive_span L)) mr,rb,n⟩

private theorem emit_exact (s d : Value) (read : Entry → Value)
    (zero : Same d (atom 0) → Same (read (s,d)) (atom 0)) :
    Same (fold read (emit s d)) (read (s,d)) := by
  unfold emit
  by_cases q : sameBit d (atom 0)=true
  · rw [if_pos q]
    exact (zero ((sameBit_iff _ _).mp q)).symm
  · rw [if_neg q]
    exact neutral _

private theorem zero_fold (xs : List Entry) : Same (fold (fun _=>atom 0) xs) (atom 0) := by
  induction xs with
  | nil => exact rfl
  | cons _ _ ih => exact same_trans (GaugeReplay.carryAdd rfl ih) (neutral _)

theorem sums_to_total (p : Tree a b) : Same (fold Prod.snd (ledger p)) (total p) := by
  induction p with
  | leaf _ _ => exact rfl
  | @join a m b L R l r =>
    have q := emit_exact m (offset (raw L) (raw R) m) Prod.snd (fun z=>z)
    refine same_trans (append _ (ledger L) _) ?_
    refine same_trans (GaugeReplay.carryAdd l (same_trans (append _ _ _) (GaugeReplay.carryAdd q r))) ?_
    change Same (add (total L) (add (offset (raw L) (raw R) m) (total R)))
      (add (add (total L) (offset (raw L) (raw R) m)) (total R))
    rw [assoc]
    exact rfl

theorem prefix_exact (p : Tree a b) (x : Value) : Same (prefixRead (ledger p) x) (prefixSum p x) := by
  induction p with
  | leaf _ _ => exact rfl
  | @join a m b L R l r =>
    let d := offset (raw L) (raw R) m
    change Same (fold (upTo x) (ledger L++ (emit m d++ledger R)))
      (if x.v*m.d<m.v*x.d then prefixSum L x else add (add (total L) d) (prefixSum R x))
    refine same_trans (append _ (ledger L) _) ?_
    have q := emit_exact m d (upTo x) (by
      intro f
      unfold upTo
      by_cases h : x.v*m.d<m.v*x.d
      · rw [if_pos h];exact rfl
      · rw [if_neg h];exact f)
    refine same_trans (GaugeReplay.carryAdd rfl (same_trans (append _ _ _) (GaugeReplay.carryAdd q rfl))) ?_
    change Same (add (fold (upTo x) (ledger L)) (add (upTo x (m,d)) (fold (upTo x) (ledger R)))) _
    unfold upTo at *
    by_cases h : x.v*m.d<m.v*x.d
    · rw [if_pos h,if_pos h]
      have e : Same (fold (upTo x) (ledger R)) (atom 0) :=
        same_trans (fold_congr _ (by
          intro e mem
          unfold upTo
          rw [if_pos (show x.v*e.1.d<e.1.v*x.d from
            TubePatch.smaller h (weak (ledger_entries R mem).1))]
          exact rfl)) (zero_fold _)
      exact same_trans (GaugeReplay.carryAdd l (same_trans (GaugeReplay.carryAdd rfl e) (neutral _)))
        (neutral _)
    · rw [if_neg h,if_neg h]
      have e : Same (fold (upTo x) (ledger L)) (total L) :=
        same_trans (fold_congr _ (by
          intro e mem
          unfold upTo
          have q := transV (weak (ledger_entries L mem).2.1) (order h)
          rw [if_neg (fun f=>noLt q f)]
          exact rfl)) (sums_to_total L)
      refine same_trans (GaugeReplay.carryAdd e (GaugeReplay.carryAdd rfl r)) ?_
      rw [assoc]
      exact rfl

theorem corrected_exact (p : Tree a b) (x y : Value) :
    Same (corrected (ledger p) (raw p) x y) (adjusted p x y) :=
  GaugeReplay.carryAdd rfl (GaugeReplay.carryAdd (prefix_exact p y)
    (WindowPacket.neg_same (prefix_exact p x)))

/-- Positional receipt validation uses rational identity, not spelling identity.
    A receipt has no missing, extra or permuted nonzero entries. -/
def validate : List Entry → List Entry → Bool
  | [],[] => true
  | e::es,f::fs =>
    if sameBit e.1 f.1=true then
      if sameBit e.2 f.2=true then validate es fs else false
    else false
  | _,_ => false

def Matches : List Entry → List Entry → Prop
  | [],[] => True
  | e::es,f::fs => Same e.1 f.1 ∧ Same e.2 f.2 ∧ Matches es fs
  | _,_ => False

theorem validate_iff (es fs : List Entry) : validate es fs=true ↔ Matches es fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => exact ⟨fun _=>True.intro,fun _=>rfl⟩
    | cons _ _ => exact ⟨(fun h=>nomatch h),(fun f=>False.elim f)⟩
  | cons e es ih =>
    cases fs with
    | nil => exact ⟨(fun h=>nomatch h),(fun f=>False.elim f)⟩
    | cons f fs =>
      change (if sameBit e.1 f.1=true then
        if sameBit e.2 f.2=true then validate es fs else false
        else false)=true ↔ Same e.1 f.1 ∧ Same e.2 f.2 ∧ Matches es fs
      constructor
      · intro h
        by_cases q : sameBit e.1 f.1=true
        · rw [if_pos q] at h
          by_cases v : sameBit e.2 f.2=true
          · rw [if_pos v] at h
            exact ⟨(sameBit_iff _ _).mp q,(sameBit_iff _ _).mp v,(ih _).mp h⟩
          · rw [if_neg v] at h
            exact nomatch h
        · rw [if_neg q] at h
          exact nomatch h
      · rintro ⟨q,v,r⟩
        rw [if_pos ((sameBit_iff _ _).mpr q),if_pos ((sameBit_iff _ _).mpr v)]
        exact (ih _).mpr r

theorem prefix_preserved {es fs : List Entry} (h : Matches es fs) (x : Value) :
    Same (prefixRead es x) (prefixRead fs x) := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => exact rfl
    | cons _ _ => exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim h
    | cons f fs =>
      obtain ⟨p,q,r⟩ := h
      apply GaugeReplay.carryAdd _ (ih r)
      unfold upTo
      by_cases z : x.v*e.1.d<e.1.v*x.d
      · rw [if_pos z,if_pos (show x.v*f.1.d<f.1.v*x.d from GaugeReplay.carryLt rfl p z)]
        exact rfl
      · rw [if_neg z,if_neg (show ¬x.v*f.1.d<f.1.v*x.d from fun s=>z (GaugeReplay.carryLt rfl p.symm s))]
        exact q

theorem accepted {p : Tree a b} {es : List Entry} (h : validate es (ledger p)=true)
    (x y : Value) : Same (corrected es (raw p) x y) (adjusted p x y) := by
  have e := (validate_iff _ _).mp h
  refine same_trans (GaugeReplay.carryAdd rfl (GaugeReplay.carryAdd
     (prefix_preserved e y) (WindowPacket.neg_same (prefix_preserved e x)))) ?_
  exact corrected_exact p x y

theorem receipts {p : Tree a b} {G : RationalDensity.Graph} (h : Certified p G)
    {es : List Entry} (e : validate es (ledger p)=true) :
    RationalCancellationTransfer.RationalExact G a b (corrected es (raw p)) := by
  intro x y ax xy yb
  have r := (GlobalSeamJumps.rational h).2 x y ax xy yb
  have s := accepted e x y
  constructor
  · intro j hj
    obtain ⟨n,f⟩ := r.1 j hj
    refine ⟨n,?_⟩
    rintro v _ hv ⟨_,_,rfl⟩ z
    exact f v _ hv ⟨n,Nat.le_refl _,rfl⟩ (GaugeReplay.carrySep s rfl z)
  · intro j hj
    obtain ⟨n,f⟩ := r.2 j hj
    refine ⟨n,?_⟩
    rintro _ v ⟨_,_,rfl⟩ hv z
    exact f _ v ⟨n,Nat.le_refl _,rfl⟩ hv (GaugeReplay.carrySep rfl s z)

theorem represented {p : Tree a b} {G : RationalDensity.Graph} (h : Certified p G)
    {es : List Entry} (e : validate es (ledger p)=true) {X Y : CutHost.Point}
    (s : RealWindow.Span a b X Y) :
    NamedGraph.Agree (RealWindow.readings G a b X Y)
      (JointTailTransfer.paired (corrected es (raw p))
        (NamedWindowTransfer.restrict a b X) (NamedWindowTransfer.restrict a b Y)) := by
  have g := (GlobalSeamJumps.rational h).1
  have q := receipts h e
  exact RationalCancellationTransfer.represented g s q (GaugeJointConvergence0940.joint_cauchy g s q)

theorem opposite_fixture :
    validate [(atom 1,atom (-1)),(atom 2,atom 1)]
      (ledger ZeroSeamCriterion.canceled)=true := rfl

#print axioms represented
#print axioms opposite_fixture
#print axioms validate_iff
#print axioms prefix_preserved
#print axioms accepted
#print axioms receipts
#print axioms ledger_entries
#print axioms sums_to_total
#print axioms prefix_exact
#print axioms corrected_exact
end SeamLedger
