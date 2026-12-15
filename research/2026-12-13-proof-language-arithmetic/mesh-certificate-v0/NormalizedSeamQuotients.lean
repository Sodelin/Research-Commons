import PiecewiseCheckedQuotient
set_option autoImplicit false
namespace NormalizedSeamQuotients
open ModulusZone (Value)
open RationalDensity (Graph)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV assoc exchange symV negative)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)
open NamedGraph (Agree constant)
open CompletedPacket (increment)
open OrdinaryFreeSeam (Integrates)
open PiecewiseCheckedQuotient (Plan Checked piece)
variable {P Q F : Value → Value} {G H : Graph} {a b c x y : Value}

def Respects (P : Value → Value) := ∀ {x y}, Same x y → Same (P x) (P y)

def shift (P : Value → Value) (v : Value) (x : Value) := add (P x) v
def offset (P Q : Value → Value) (b : Value) := add (P b) (neg (Q b))
def stitch (P Q : Value → Value) (b : Value) := piece b P (shift Q (offset P Q b))

theorem shift_respects (e : Respects P) (z : Value) : Respects (shift P z) :=
  fun s=>GaugeReplay.carryAdd (e s) rfl

theorem shift_increment (P : Value → Value) (c x y : Value) :
    Same (increment (shift P c) x y) (increment P x y) := by
  unfold increment shift
  rw [negative,exchange,←assoc,symV (add (P y) (neg (P x))) c]
  exact cancel c _

theorem seam (P Q : Value → Value) (b : Value) :
    Same (shift Q (offset P Q b) b) (P b) := by
  unfold shift offset
  rw [←assoc]
  exact cancel (Q b) (P b)

private theorem neg_same (h : Same x y) : Same (neg x) (neg y) := by
  change (-x.v)*y.d=(-y.v)*x.d
  rw [timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,timesComm y.d x.v,timesComm x.d y.v,
    show x.v*y.d=y.v*x.d from h]

private theorem inc_congr (h : Same (P x) (Q x)) (g : Same (P y) (Q y)) :
    Same (increment P x y) (increment Q x y) :=
  GaugeReplay.carryAdd g (neg_same h)

theorem value_left (p : Respects P) (q : Respects Q) (xb : le x b) :
    Same (stitch P Q b x) (P x) := by
  unfold stitch piece
  by_cases h : x.v*b.d<b.v*x.d
  · rw [if_pos h];exact rfl
  rw [if_neg h]
  have e : Same x b := anti xb (order h)
  exact same_trans (shift_respects q _ e) (same_trans (seam P Q b) (p e).symm)

theorem value_right (bx : le b x) : stitch P Q b x=shift Q (offset P Q b) x :=
  if_neg (fun h=>noLt bx h)

theorem stitch_respects (p : Respects P) (q : Respects Q) : Respects (stitch P Q b) := by
  intro x y e
  by_cases h : x.v*b.d<b.v*x.d
  · have l := weak h
    have r := GaugeReplay.carryLe e rfl l
    exact same_trans (value_left p q l) (same_trans (p e) (value_left p q r).symm)
  have l := order h
  have r := GaugeReplay.carryLe rfl e l
  rw [value_right l,value_right r]
  exact shift_respects q _ e

theorem left_increment (p : Respects P) (q : Respects Q) (xb : le x b) (yb : le y b) :
    Same (increment (stitch P Q b) x y) (increment P x y) :=
  inc_congr (value_left p q xb) (value_left p q yb)

theorem right_increment (bx : le b x) (by' : le b y) :
    Same (increment (stitch P Q b) x y) (increment Q x y) := by
  unfold increment
  rw [value_right bx,value_right by']
  exact shift_increment Q (offset P Q b) x y

theorem cross_increment (p : Respects P) (q : Respects Q) (xb : le x b) (by' : le b y) :
    Same (increment (stitch P Q b) x y) (add (increment P x b) (increment Q b y)) :=
  same_trans (LocalGaugeCancellation.splice (stitch P Q b) x b y).symm
    (GaugeReplay.carryAdd (left_increment p q xb (refl _)) (right_increment (refl _) by'))

theorem ordinary_transport
    (h : RationalCancellationTransfer.RationalExact G a b (increment P))
    (q : ∀ x y, le a x → lt x y → le y b → Same (increment P x y) (increment Q x y)) :
    RationalCancellationTransfer.RationalExact G a b (increment Q) := by
  intro x y ax xy yb
  have e := q x y ax xy yb
  have k := h x y ax xy yb
  constructor
  · intro j hj
    obtain ⟨n,f⟩ := k.1 j hj
    refine ⟨n,?_⟩
    rintro v _ hv ⟨_,_,rfl⟩ z
    exact f v _ hv ⟨n,Nat.le_refl _,rfl⟩ (GaugeReplay.carrySep e.symm rfl z)
  · intro j hj
    obtain ⟨n,f⟩ := k.2 j hj
    refine ⟨n,?_⟩
    rintro _ v ⟨_,_,rfl⟩ hv z
    exact f _ v ⟨n,Nat.le_refl _,rfl⟩ hv (GaugeReplay.carrySep rfl e.symm z)

theorem plan_transport (h : Plan P G a b) :
    ∀ Q : Value → Value,
      (∀ x y, le a x → lt x y → le y b → Same (increment P x y) (increment Q x y)) →
      Plan Q G a b := by
  induction h with
  | leaf g f => exact fun _ e=>.leaf g (ordinary_transport f e)
  | @join G H a b c l r L R =>
    intro Q h
    have ab := (OrdinaryTag.supply.mp (PiecewiseCheckedQuotient.integrates l).1).1
    have bc := (OrdinaryTag.supply.mp (PiecewiseCheckedQuotient.integrates r).1).1
    exact .join (L Q (fun x y ax xy yb=>h x y ax xy (transV yb (weak bc))))
      (R Q (fun x y bx xy yc=>h x y (transV (weak ab) bx) xy yc))

/-- Parallel to a checked piecewise quotient tree, but no input seam-value
    equation is needed. Only the cumulative primitive is normalized. -/
inductive Unaligned : (Value → Value) → Graph → Value → Value → Prop
  | source {P : Value → Value} {G : Graph} {a b : Value} :
      Checked P G a b → Unaligned P G a b
  | join {P Q : Value → Value} {G H : Graph} {a b c : Value} :
      Unaligned P G a b → Unaligned Q H b c →
      Unaligned (stitch P Q b) (FreeSeam.glue b G H) a c

theorem normalized (d : Unaligned P G a b) : Respects P ∧ Plan P G a b := by
  induction d with
  | source p => exact ⟨PiecewiseCheckedQuotient.respect p,PiecewiseCheckedQuotient.plan p _ (fun _ _ _=>rfl)⟩
  | @join P Q G H a b c _ _ L R =>
    exact ⟨stitch_respects L.1 R.1,
      .join (plan_transport L.2 _ (fun x y _ _ yb=> (left_increment L.1 R.1
        (transV (weak ‹lt x y›) yb) yb).symm))
        (plan_transport R.2 _ (fun x y bx xy _=> (right_increment bx (transV bx (weak xy))).symm))⟩

theorem exact (d : Unaligned P G a b) :
    Integrates G a b ∧ RationalCancellationTransfer.RationalExact G a b (increment P) :=
  let p := (normalized d).2
  ⟨PiecewiseCheckedQuotient.integrates p,PiecewiseCheckedQuotient.exact p⟩

theorem represented (d : Unaligned P G a b) {X Y : CutHost.Point} (s : RealWindow.Span a b X Y) :
    Agree (RealWindow.readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) := by
  obtain ⟨g,h⟩ := exact d
  have e := RationalCancellationTransfer.represented g s h (GaugeJointConvergence0940.joint_cauchy g s h)
  constructor
  · intro j hj
    obtain ⟨n,h⟩ := e.1 j hj
    exact ⟨n,fun x y hx hy=>h x y hx ((RationalCancellationTransfer.difference_late P).mpr hy)⟩
  · intro j hj
    obtain ⟨n,h⟩ := e.2 j hj
    exact ⟨n,fun x y hx hy=>h x y ((RationalCancellationTransfer.difference_late P).mpr hx) hy⟩

/-- The only discrepancy from leaving the input primitives raw is the
    seam's additive jump. This sign is normalized-minus-raw. -/
theorem raw_offset (P Q : Value → Value) (b : Value) {x y : Value}
    (xb : lt x b) (by' : le b y) :
    increment (stitch P Q b) x y =
      add (increment (piece b P Q) x y) (offset P Q b) := by
  unfold increment stitch piece shift
  have h : x.v*b.d < b.v*x.d := xb
  have k : ¬ y.v*b.d < b.v*y.d := fun e=>noLt by' e
  rw [if_pos h,if_neg k,if_pos h,if_neg k,
    assoc,symV (offset P Q b) (neg (P x)),←assoc]

open MovingWindow (atom)
open RationalProgram (verify)

def shiftedIdentity : List Value := [atom 7,atom 1]

def shiftedPrimitive : Value → Value :=
  QuotientPacket.val shiftedIdentity PiecewiseCheckedQuotient.unitDenom

def zeroPrimitive : Value → Value :=
  QuotientPacket.val PiecewiseCheckedQuotient.zeroNum PiecewiseCheckedQuotient.unitDenom

def normalizedHinge : Value → Value := stitch zeroPrimitive shiftedPrimitive (atom 0)

def hingeGraph : Graph :=
  FreeSeam.glue (atom 0)
    (QuotientPacket.slope PiecewiseCheckedQuotient.zeroNum PiecewiseCheckedQuotient.unitDenom)
    (QuotientPacket.slope shiftedIdentity PiecewiseCheckedQuotient.unitDenom)

theorem hinge :
    Unaligned normalizedHinge hingeGraph (atom (-1)) (atom 1) := by
  exact .join (.source (.leaf PiecewiseCheckedQuotient.zeroNum PiecewiseCheckedQuotient.unitDenom
    (n:=2) (PiecewiseCheckedQuotient.guardTree (atom (-1)) (atom 0) 7)
    (by change (-1:Int)<0;decide) (by decide)))
    (.source (.leaf shiftedIdentity PiecewiseCheckedQuotient.unitDenom
    (n:=2) (PiecewiseCheckedQuotient.guardTree (atom 0) (atom 1) 7)
    (by change (0:Int)<1;decide) (by decide)))

theorem hinge_exact :
    ¬Same (zeroPrimitive (atom 0)) (shiftedPrimitive (atom 0)) ∧
    Same (increment (piece (atom 0) zeroPrimitive shiftedPrimitive) (atom (-1)) (atom 1)) (atom 8) ∧
    Same (increment normalizedHinge (atom (-1)) (atom 1)) (atom 1) ∧
    RationalCancellationTransfer.RationalExact hingeGraph (atom (-1)) (atom 1) (increment normalizedHinge) := by
  refine ⟨?_,?_,?_,(exact hinge).2⟩ <;> (unfold Same;decide)

#print axioms raw_offset
#print axioms hinge_exact
#print axioms shift_increment
#print axioms seam
#print axioms cross_increment
#print axioms normalized
#print axioms exact
#print axioms represented
end NormalizedSeamQuotients
