import NormalizedSeamQuotients
set_option autoImplicit false
namespace GlobalSeamJumps
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open CompletedPacket (increment)
open MovingWindow (atom)
open Spike.Stack (transV assoc exchange symV negative)
open PiecewiseCheckedQuotient (piece Checked)
open NormalizedSeamQuotients (Unaligned stitch offset)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
variable {a b c x y : Value}

inductive Tree : Value → Value → Type
  | leaf {a b : Value} (P : Value → Value) : lt a b → Tree a b
  | join {a b c : Value} : Tree a b → Tree b c → Tree a c

def raw : {a b : Value} → Tree a b → Value → Value
  | _,_,.leaf P _ => P
  | _,_,@Tree.join _ b _ L R => piece b (raw L) (raw R)

def normalized : {a b : Value} → Tree a b → Value → Value
  | _,_,.leaf P _ => P
  | _,_,@Tree.join _ b _ L R => stitch (normalized L) (normalized R) b

def total : {a b : Value} → Tree a b → Value
  | _,_,.leaf _ _ => atom 0
  | _,_,@Tree.join _ b _ L R =>
    add (add (total L) (offset (raw L) (raw R) b)) (total R)

/-- Sum of corrections from precisely the raw seams at or to the left
    of the queried coordinate. Sign is left value minus right value. -/
def prefixSum : {a b : Value} → Tree a b → Value → Value
  | _,_,.leaf _ _, _ => atom 0
  | _,_,@Tree.join _ b _ L R, x =>
    if x.v*b.d<b.v*x.d then prefixSum L x
    else add (add (total L) (offset (raw L) (raw R) b)) (prefixSum R x)

theorem positive_span (t : Tree a b) : lt a b := by
  induction t with
  | leaf _ h => exact h
  | join _ _ l r => exact TubePatch.smaller l (weak r)

theorem prefix_left (t : Tree a b) : prefixSum t a=atom 0 := by
  induction t with
  | leaf _ _ => rfl
  | @join a b c L R l _ =>
    change (if a.v*b.d<b.v*a.d then prefixSum L a else _) = _
    have f : a.v*b.d < b.v*a.d := positive_span L
    rw [if_pos f,l]

theorem prefix_right (t : Tree a b) : prefixSum t b=total t := by
  induction t with
  | leaf _ _ => rfl
  | @join a b c L R _ r =>
    change (if c.v*b.d<b.v*c.d then prefixSum L c else _) = _
    rw [if_neg (fun h=>noLt (weak (positive_span R)) h),r]
    rfl

private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [zeroTimes,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm x.d 1,Int.one_mul]

private theorem neg_same (e : Same x y) : Same (neg x) (neg y) := by
  change (-x.v)*y.d=(-y.v)*x.d
  rw [timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,timesComm y.d x.v,timesComm x.d y.v,
    show x.v*y.d=y.v*x.d from e]

private theorem regroup (r j l t q : Value) :
    add (add r j) (add (add l t) (neg q)) =
      add r (add (add t (add l (neg q))) j) := by
  rw [assoc r,symV j (add (add l t) (neg q)),symV l t,assoc t l (neg q)]

theorem point_identity (t : Tree a b) (x : Value) :
    Same (normalized t x) (add (raw t x) (prefixSum t x)) := by
  induction t generalizing x with
  | leaf _ _ => exact (neutral _).symm
  | @join a b c L R l r =>
    unfold normalized NormalizedSeamQuotients.stitch raw piece prefixSum
    by_cases h : x.v*b.d < b.v*x.d
    · rw [if_pos h,if_pos h,if_pos h]
      exact l x
    rw [if_neg h,if_neg h,if_neg h]
    have LB := l b
    have RB := r b
    rw [prefix_right] at LB
    rw [prefix_left] at RB
    have rb := same_trans RB (neutral _)
    refine same_trans (GaugeReplay.carryAdd (r x) (GaugeReplay.carryAdd LB (neg_same rb))) ?_
    rw [regroup]
    exact rfl

def adjusted (t : Tree a b) (x y : Value) : Value :=
  add (increment (raw t) x y) (increment (prefixSum t) x y)

theorem interval_identity (t : Tree a b) (x y : Value) :
    Same (increment (normalized t) x y) (adjusted t x y) := by
  unfold adjusted increment
  refine same_trans (GaugeReplay.carryAdd (point_identity t y) (neg_same (point_identity t x))) ?_
  rw [negative,exchange]
  exact rfl

theorem whole_identity (t : Tree a b) :
    Same (increment (normalized t) a b) (add (increment (raw t) a b) (total t)) := by
  refine same_trans (interval_identity t a b) (GaugeReplay.carryAdd rfl ?_)
  unfold increment
  rw [prefix_left,prefix_right]
  exact same_trans (GaugeReplay.carryAdd rfl (show Same (neg (atom 0)) (atom 0) from rfl)) (neutral _)

inductive Certified : {a b : Value} → Tree a b → Graph → Prop
  | leaf {a b : Value} {P : Value → Value} {ab : lt a b} {G : Graph} :
      Checked P G a b → Certified (.leaf P ab) G
  | join {a b c : Value} {L : Tree a b} {R : Tree b c} {G H : Graph} :
      Certified L G → Certified R H → Certified (.join L R) (FreeSeam.glue b G H)

theorem unaligned {t : Tree a b} {G : Graph} (h : Certified t G) :
    Unaligned (normalized t) G a b := by
  induction h with
  | leaf h => exact .source h
  | join _ _ p q => exact .join p q

theorem rational {t : Tree a b} {G : Graph} (h : Certified t G) :
    Integrates G a b ∧ RationalCancellationTransfer.RationalExact G a b (adjusted t) := by
  obtain ⟨g,e⟩ := NormalizedSeamQuotients.exact (unaligned h)
  refine ⟨g,?_⟩
  intro x y ax xy yb
  have s := interval_identity t x y
  have k := e x y ax xy yb
  constructor
  · intro j hj
    obtain ⟨n,f⟩ := k.1 j hj
    refine ⟨n,?_⟩
    rintro v _ hv ⟨_,_,rfl⟩ z
    exact f v _ hv ⟨n,Nat.le_refl _,rfl⟩ (GaugeReplay.carrySep s.symm rfl z)
  · intro j hj
    obtain ⟨n,f⟩ := k.2 j hj
    refine ⟨n,?_⟩
    rintro _ v ⟨_,_,rfl⟩ hv z
    exact f _ v ⟨n,Nat.le_refl _,rfl⟩ hv (GaugeReplay.carrySep rfl s.symm z)

/-- Keep raw increment and jump correction correlated at the same endpoint
    probes. Neither separate summand need converge at an interior seam. -/
theorem represented {t : Tree a b} {G : Graph} (h : Certified t G)
    {X Y : CutHost.Point} (s : RealWindow.Span a b X Y) :
    Agree (RealWindow.readings G a b X Y)
      (JointTailTransfer.paired (adjusted t)
        (NamedWindowTransfer.restrict a b X) (NamedWindowTransfer.restrict a b Y)) := by
  obtain ⟨g,e⟩ := rational h
  exact RationalCancellationTransfer.represented g s e (GaugeJointConvergence0940.joint_cauchy g s e)

def ledger : {a b : Value} → Tree a b → List Value
  | a,b,.leaf P _ => [increment P a b]
  | _,_,.join L R => ledger L ++ ledger R

def readLedger : List Value → Value
  | [] => atom 0
  | x::xs => add x (readLedger xs)

private theorem ledger_append (u v : List Value) :
    Same (readLedger (u++v)) (add (readLedger u) (readLedger v)) := by
  induction u with
  | nil =>
    change Same (readLedger v) (add (atom 0) (readLedger v))
    rw [symV (atom 0)]
    exact (neutral _).symm
  | cons x xs ih =>
    change Same (add x (readLedger (xs++v))) (add (add x (readLedger xs)) (readLedger v))
    rw [assoc x]
    exact GaugeReplay.carryAdd rfl ih

theorem ledger_correct {t : Tree a b} {G : Graph} (h : Certified t G) :
    Same (increment (normalized t) a b) (readLedger (ledger t)) := by
  induction h with
  | leaf _ => exact (neutral _).symm
  | @join a b c L R G H l r g h =>
    have e := NormalizedSeamQuotients.cross_increment
      ((NormalizedSeamQuotients.normalized (unaligned l)).1)
      ((NormalizedSeamQuotients.normalized (unaligned r)).1)
      (weak (positive_span L)) (weak (positive_span R))
    exact same_trans e (same_trans (GaugeReplay.carryAdd g h) (ledger_append (ledger L) (ledger R)).symm)

theorem grouping {p q : Tree a b} {G H : Graph} (hp : Certified p G) (hq : Certified q H)
    (e : ledger p=ledger q) :
    Same (increment (normalized p) a b) (increment (normalized q) a b) :=
  same_trans (ledger_correct hp) (same_trans (show Same (readLedger (ledger p)) (readLedger (ledger q))
    from e ▸ rfl) (ledger_correct hq).symm)

inductive SameLedger : List Value → List Value → Prop
  | nil : SameLedger [] []
  | cons {x y : Value} {u v : List Value} : Same x y → SameLedger u v → SameLedger (x::u) (y::v)

private theorem semantic_ledger {u v : List Value} (e : SameLedger u v) :
    Same (readLedger u) (readLedger v) := by
  induction e with
  | nil => exact rfl
  | cons p _ q => exact GaugeReplay.carryAdd p q

theorem semantic_grouping {p q : Tree a b} {G H : Graph} (hp : Certified p G) (hq : Certified q H)
    (e : SameLedger (ledger p) (ledger q)) :
    Same (increment (normalized p) a b) (increment (normalized q) a b) :=
  same_trans (ledger_correct hp) (same_trans (semantic_ledger e) (ledger_correct hq).symm)

#print axioms semantic_grouping
#print axioms ledger_correct
#print axioms grouping
#print axioms prefix_left
#print axioms prefix_right
#print axioms point_identity
#print axioms interval_identity
#print axioms whole_identity
#print axioms rational
#print axioms represented
end GlobalSeamJumps
