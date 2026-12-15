import GlobalSeamJumps
set_option autoImplicit false
namespace ZeroSeamCriterion
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV assoc symV)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open GlobalSeamJumps (Tree raw normalized total prefixSum adjusted)
open CompletedPacket (increment)
open NormalizedSeamQuotients (offset)
variable {a b c x y z : Value}

private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [zeroTimes,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm x.d 1,Int.one_mul]

private theorem add_cancel (h : Same (add x y) (add x z)) : Same y z := by
  have e := GaugeReplay.carryAdd h (show Same (neg x) (neg x) from rfl)
  exact same_trans (cancel x y).symm (same_trans e (cancel x z))

private theorem correction_zero (h : Same (add x y) x) : Same y (atom 0) :=
  add_cancel (same_trans h (neutral x).symm)

theorem offset_zero {x y : Value} :
    Same (add x (neg y)) (atom 0) ↔ Same x y := by
  change (x.v*y.d + (-y.v)*x.d)*1=0*(x.d*y.d) ↔ x.v*y.d=y.v*x.d
  rw [timesComm _ 1,Int.one_mul,zeroTimes,timesComm (-y.v),timesNeg,timesComm x.d y.v]
  constructor
  · intro e
    have d := congrArg (fun t : Int=>t+(y.v*x.d)) e
    dsimp only at d
    rw [PairArithmetic.asc,comm (-(y.v*x.d)),inverse,Int.add_zero,comm 0,Int.add_zero] at d
    exact d
  · intro e
    rw [e,inverse]

def Quiet : {a b : Value} → Tree a b → Prop
  | _,_,.leaf _ _ => True
  | _,_,@Tree.join _ b _ L R => Quiet L ∧ Quiet R ∧ Same (raw L b) (raw R b)

def ZeroPrefixes (t : Tree a b) :=
  ∀ x, le a x → le x b → Same (prefixSum t x) (atom 0)

def AllRaw (t : Tree a b) :=
  ∀ x y, le a x → lt x y → le y b →
    Same (increment (raw t) x y) (increment (normalized t) x y)

theorem prefix_before (t : Tree a b) (h : le x a) : prefixSum t x=atom 0 := by
  induction t with
  | leaf _ _=>rfl
  | @join a b c L R l _ =>
    have e : x.v*b.d<b.v*x.d := TubePatch.larger h (GlobalSeamJumps.positive_span L)
    change (if x.v*b.d<b.v*x.d then _ else _)=_
    rw [if_pos e]
    exact l h

/-- The last finite seam has passed strictly before the right endpoint. -/
theorem tail (t : Tree a b) :
    ∃ z, le a z ∧ lt z b ∧ ∀ x, le z x → prefixSum t x=total t := by
  induction t with
  | @leaf a b _ h => exact ⟨a,refl _,h,fun _ _=>rfl⟩
  | @join a b c L R _ r =>
    obtain ⟨z,bz,zc,h⟩ := r
    refine ⟨z,transV (weak (GlobalSeamJumps.positive_span L)) bz,zc,?_⟩
    intro x zx
    change (if x.v*b.d<b.v*x.d then _ else _)=_
    rw [if_neg (fun e=>noLt (transV bz zx) e),h x zx]
    rfl

theorem quiet_prefixes (t : Tree a b) (q : Quiet t) :
    ∀ x, Same (prefixSum t x) (atom 0) := by
  induction t with
  | leaf _ _ => exact fun _=>rfl
  | @join a b c L R l r =>
    obtain ⟨qL,qR,e⟩ := q
    intro x
    change Same (if x.v*b.d<b.v*x.d then _ else _) _
    by_cases h : x.v*b.d<b.v*x.d
    · rw [if_pos h]
      exact l qL x
    rw [if_neg h]
    have z := l qL b
    rw [GlobalSeamJumps.prefix_right] at z
    exact same_trans (GaugeReplay.carryAdd (GaugeReplay.carryAdd z ((offset_zero).mpr e)) (r qR x)) rfl

theorem prefixes_quiet (t : Tree a b) (z : ZeroPrefixes t) : Quiet t := by
  induction t with
  | leaf _ _ => exact True.intro
  | @join a b c L R l r =>
    have bc := weak (GlobalSeamJumps.positive_span R)
    have ab := weak (GlobalSeamJumps.positive_span L)
    obtain ⟨t,at',tb,f⟩ := tail L
    have tt := z t at' (transV (weak tb) bc)
    have tb' : t.v*b.d < b.v*t.d := tb
    change Same (if t.v*b.d<b.v*t.d then prefixSum L t else _) (atom 0) at tt
    rw [if_pos tb',f t (refl _)] at tt
    have atb := z b ab bc
    change Same (if b.v*b.d<b.v*b.d then _ else _) (atom 0) at atb
    rw [if_neg (fun e=>noLt (refl _) e),GlobalSeamJumps.prefix_left] at atb
    have addZero := same_trans (neutral _).symm atb
    have jump : Same (offset (raw L) (raw R) b) (atom 0) := by
      have u := same_trans (GaugeReplay.carryAdd tt.symm rfl) addZero
      rw [symV (atom 0)] at u
      exact same_trans (neutral _).symm u
    refine ⟨l ?_,r ?_,(offset_zero).mp jump⟩
    · intro x ax xb
      by_cases e : x.v*b.d<b.v*x.d
      · have zx := z x ax (transV xb bc)
        change Same (if x.v*b.d<b.v*x.d then prefixSum L x else _) _ at zx
        rw [if_pos e] at zx
        exact zx
      rw [f x (transV (weak tb) (order e))]
      exact tt
    · intro x bx xc
      have zx := z x (transV ab bx) xc
      change Same (if x.v*b.d<b.v*x.d then _ else _) _ at zx
      rw [if_neg (fun e=>noLt bx e)] at zx
      have u := same_trans (GaugeReplay.carryAdd (GaugeReplay.carryAdd tt.symm jump.symm) rfl) zx
      change Same (add (atom 0) (prefixSum R x)) (atom 0) at u
      rw [symV (atom 0)] at u
      exact same_trans (neutral _).symm u

private theorem neg_same (e : Same x y) : Same (neg x) (neg y) := by
  change (-x.v)*y.d=(-y.v)*x.d
  rw [timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,timesComm y.d x.v,timesComm x.d y.v,
    show x.v*y.d=y.v*x.d from e]

def OriginOnly (t : Tree a b) :=
  ∀ y, lt a y → le y b → Same (increment (raw t) a y) (increment (normalized t) a y)

theorem origin_iff (t : Tree a b) : OriginOnly t ↔ Quiet t := by
  constructor
  · intro h
    apply prefixes_quiet
    intro y ay yb
    by_cases e : a.v*y.d<y.v*a.d
    · have p := correction_zero (same_trans (GlobalSeamJumps.interval_identity t a y).symm
        (h y e yb).symm)
      unfold increment at p
      rw [GlobalSeamJumps.prefix_left] at p
      change Same (add (prefixSum t y) (atom 0)) (atom 0) at p
      exact same_trans (neutral _).symm p
    rw [prefix_before t (order e)]
    exact rfl
  · intro h y _ _
    have p := quiet_prefixes t h a
    have q := quiet_prefixes t h y
    have z : Same (increment (prefixSum t) a y) (atom 0) :=
      same_trans (GaugeReplay.carryAdd q (neg_same p)) rfl
    exact (same_trans (GlobalSeamJumps.interval_identity t a y)
      (same_trans (GaugeReplay.carryAdd rfl z) (neutral _))).symm

theorem all_iff (t : Tree a b) : AllRaw t ↔ Quiet t := by
  constructor
  · intro h
    exact (origin_iff t).mp (fun y ay yb=>h a y (refl _) ay yb)
  · intro h x y _ _ _
    have p := quiet_prefixes t h x
    have q := quiet_prefixes t h y
    have z : Same (increment (prefixSum t) x y) (atom 0) :=
      same_trans (GaugeReplay.carryAdd q (neg_same p)) rfl
    exact (same_trans (GlobalSeamJumps.interval_identity t x y)
      (same_trans (GaugeReplay.carryAdd rfl z) (neutral _))).symm

theorem whole_iff (t : Tree a b) :
    Same (increment (raw t) a b) (increment (normalized t) a b) ↔ Same (total t) (atom 0) := by
  constructor
  · intro p
    exact correction_zero (same_trans (GlobalSeamJumps.whole_identity t).symm p.symm)
  · intro p
    exact (same_trans (GlobalSeamJumps.whole_identity t)
      (same_trans (GaugeReplay.carryAdd rfl p) (neutral _))).symm

def canceled : Tree (atom 0) (atom 3) :=
  .join (.leaf (a:=atom 0) (b:=atom 1) (fun _=>atom 0) (by change (0:Int)<1;decide))
    (.join (.leaf (a:=atom 1) (b:=atom 2) (fun _=>atom 1) (by change (1:Int)<2;decide))
      (.leaf (a:=atom 2) (b:=atom 3) (fun _=>atom 0) (by change (2:Int)<3;decide)))

theorem canceled_whole :
    Same (increment (raw canceled) (atom 0) (atom 3))
      (increment (normalized canceled) (atom 0) (atom 3)) ∧ ¬AllRaw canceled := by
  constructor
  · unfold Same
    decide
  · intro h
    have q := (all_iff canceled).mp h
    change True ∧ (True ∧ True ∧ Same (atom 1) (atom 0)) ∧ Same (atom 0) (atom 1) at q
    have e := q.2.2
    change (0:Int)=1 at e
    contradiction

#print axioms offset_zero
#print axioms tail
#print axioms quiet_prefixes
#print axioms prefixes_quiet
#print axioms origin_iff
#print axioms whole_iff
#print axioms all_iff
#print axioms canceled_whole
end ZeroSeamCriterion
