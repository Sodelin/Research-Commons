import ApproximateSpokes
import ExactReadoutRelation0955
set_option autoImplicit false
namespace EndpointSpokeObstruction
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open RelationalTail (Supply Sep)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open CompletedPacket (increment)
open PiecewiseCheckedQuotient (Checked piece guardTree zeroNum unitDenom)

def a := atom (-1)
def c := atom 0
def x := atom 1
def y := atom 2
def z := atom 3
def b := atom 4

def upNum : List Value := [atom (-1),atom 1]
def downNum : List Value := [atom 3,atom (-1)]
def Z := QuotientPacket.val zeroNum unitDenom
def U := QuotientPacket.val upNum unitDenom
def D := QuotientPacket.val downNum unitDenom
def H0 := QuotientPacket.slope zeroNum unitDenom
def HU := QuotientPacket.slope upNum unitDenom
def HD := QuotientPacket.slope downNum unitDenom
def hump : Value → Value := piece z (piece y (piece x Z U) D) Z
def humpGraph : Graph := FreeSeam.glue z (FreeSeam.glue y (FreeSeam.glue x H0 HU) HD) H0

private theorem ab : lt a b := by change (-1:Int)<4;decide
private theorem ac : lt a c := by change (-1:Int)<0;decide
private theorem cb : lt c b := by change (0:Int)<4;decide
private theorem cx : lt c x := by change (0:Int)<1;decide
private theorem xy : lt x y := by change (1:Int)<2;decide
private theorem zb : lt z b := by change (3:Int)<4;decide

theorem base_plan : Checked Z H0 a b := by
  exact .leaf zeroNum unitDenom (n:=2) (guardTree a b 8) ab (by decide)

theorem hump_plan : Checked hump humpGraph a b := by
  have l : Checked Z H0 a x := .leaf zeroNum unitDenom (n:=2) (guardTree a x 8)
    (by change (-1:Int)<1;decide) (by decide)
  have m : Checked U HU x y := .leaf upNum unitDenom (n:=2) (guardTree x y 8) xy (by decide)
  have n : Checked D HD y z := .leaf downNum unitDenom (n:=2) (guardTree y z 8)
    (by change (2:Int)<3;decide) (by decide)
  have r : Checked Z H0 z b := .leaf zeroNum unitDenom (n:=2) (guardTree z b 8) zb (by decide)
  exact .join (.join (.join l m (by unfold Same;decide)) n (by unfold Same;decide))
    r (by unfold Same;decide)

private theorem z_v (t : Value) : (Z t).v=0 := by
  change 0*(RationalProgram.inv (FiniteHornerModulus.eval t unitDenom)).v=0
  exact zeroTimes _

private theorem zero_inc (p : Value → Value) {u v : Value} (a' : (p u).v=0) (b' : (p v).v=0) :
    Same (increment p u v) (atom 0) := by
  change ((p v).v*(p u).d+(-(p u).v)*(p v).d)*1=0*((p v).d*(p u).d)
  rw [a',b',Int.neg_zero,zeroTimes,zeroTimes,Int.add_zero,zeroTimes,zeroTimes]

private theorem left_region {t : Value} (tc : lt t c) : hump t=Z t := by
  have tz : t.v*z.d<z.v*t.d := TubePatch.smaller tc (show le c z from by decide)
  have ty : t.v*y.d<y.v*t.d := TubePatch.smaller tc (show le c y from by decide)
  have tx : t.v*x.d<x.v*t.d := TubePatch.smaller tc (weak cx)
  unfold hump piece
  rw [if_pos tz,if_pos ty,if_pos tx]

private theorem last_region {t : Value} (zt : le z t) : hump t=Z t := by
  unfold hump piece
  rw [if_neg (fun e=>noLt zt e)]

private theorem c_v : (hump c).v=0 := by decide

private theorem con_supply (v : Value) : Supply (constant v) := fun n=>⟨v,n,Nat.le_refl _,rfl⟩

theorem base_values {u v : Value} (au : le a u) (uv : lt u v) (vb : le v b) :
    Agree (ordinary H0 u v) (constant (atom 0)) :=
  ExactReadoutRelation0955.recode (zero_inc Z (z_v u) (z_v v))
    ((PiecewiseCheckedQuotient.quotient_exact base_plan).2 u v au uv vb)

private theorem same_zero {u v : Value} (au : le a u) (uv : lt u v) (vb : le v b)
    (pu : (hump u).v=0) (pv : (hump v).v=0) :
    Agree (ordinary H0 u v) (ordinary humpGraph u v) := by
  have q := ExactReadoutRelation0955.recode (zero_inc hump pu pv)
    ((PiecewiseCheckedQuotient.quotient_exact hump_plan).2 u v au uv vb)
  exact NamedGraph.trans (con_supply (atom 0)) (base_values au uv vb) ⟨q.2,q.1⟩

theorem all_left {t : Value} (at' : le a t) (tc : lt t c) :
    Agree (ordinary H0 t c) (ordinary humpGraph t c) :=
  same_zero at' tc (weak cb) ((left_region tc).symm ▸ z_v t) c_v

theorem all_right_collar {t : Value} (zt : le z t) (tb : le t b) :
    Agree (ordinary H0 c t) (ordinary humpGraph c t) :=
  same_zero (weak ac) (TubePatch.smaller (show lt c z from by change (0:Int)<3;decide) zt) tb
    c_v ((last_region zt).symm ▸ z_v t)

theorem cofinal_left : CofinalEndpointSpokes.Left H0 humpGraph a c := by
  intro t at' tc
  obtain ⟨u,l,r⟩ := CutHost.dense (CutHost.embed.mpr at')
  have au := CutHost.embed.mp l
  have ut := CutHost.embed.mp r
  exact ⟨u,au,ut,all_left (weak au) (TubePatch.smaller ut (weak tc))⟩

theorem cofinal_right : CofinalEndpointSpokes.Right H0 humpGraph c b := by
  intro t _ tb
  obtain ⟨u,tu,zu,ub⟩ : ∃ u, lt t u ∧ le z u ∧ lt u b := by
    by_cases e : t.v*z.d<z.v*t.d
    · exact ⟨z,e,refl _,zb⟩
    · obtain ⟨u,v,w⟩ := CutHost.dense (CutHost.embed.mpr tb)
      have tu := CutHost.embed.mp v
      exact ⟨u,tu,Spike.Stack.transV (order e) (weak tu),CutHost.embed.mp w⟩
  exact ⟨u,tu,ub,all_right_collar zu (weak ub)⟩

theorem internal_disagreement :
    ¬Agree (ordinary H0 x y) (ordinary humpGraph x y) := by
  have at' : le a x := by change (-1:Int)≤1;decide
  have yb : le y b := by change (2:Int)≤4;decide
  have p := base_values at' xy yb
  have q := ExactReadoutRelation0955.recode (show Same (increment hump x y) (atom 1) from by
    unfold Same;decide) ((PiecewiseCheckedQuotient.quotient_exact hump_plan).2 x y at' xy yb)
  have hg := (PiecewiseCheckedQuotient.quotient_exact base_plan).1
  have hh := (PiecewiseCheckedQuotient.quotient_exact hump_plan).1
  intro e
  have u := NamedGraph.trans (IntrinsicNamedAddition.self_supplied hg x y at' xy yb) ⟨p.2,p.1⟩ e
  have v := NamedGraph.trans (IntrinsicNamedAddition.self_supplied hh x y at' xy yb) u q
  obtain ⟨n,h⟩ := v.2 1 (positive 0)
  have sep : Sep 1 (atom 0) (atom 1) := by change (1:Int)≤1;exact refl _
  exact h (atom 1) (atom 0) ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ sep

theorem witnessed_failure :
    Integrates H0 a b ∧ Integrates humpGraph a b ∧
    CofinalEndpointSpokes.Left H0 humpGraph a c ∧ CofinalEndpointSpokes.Right H0 humpGraph c b ∧
    ¬RationalDeterminesRepresented1100.IntervalAgreement H0 humpGraph a b :=
  ⟨(PiecewiseCheckedQuotient.quotient_exact base_plan).1,(PiecewiseCheckedQuotient.quotient_exact hump_plan).1,
    cofinal_left,cofinal_right,fun h=>internal_disagreement (h x y (by change (-1:Int)≤1;decide) xy (by change (2:Int)≤4;decide))⟩

theorem equal_totals :
    Agree (ordinary H0 a c) (ordinary humpGraph a c) ∧
      Agree (ordinary H0 c b) (ordinary humpGraph c b) ∧
      Agree (ordinary H0 a b) (ordinary humpGraph a b) := by
  have ha : (hump a).v=0 := by decide
  have hb : (hump b).v=0 := by decide
  exact ⟨same_zero (refl _) ac (weak cb) ha c_v,
    same_zero (weak ac) cb (refl _) c_v hb,same_zero (refl _) ab (refl _) ha hb⟩

private theorem close_actual {u v : Value} (au : le a u) (uv : lt u v) (vb : le v b)
    (e : Agree (ordinary H0 u v) (ordinary humpGraph u v)) (n : Nat) (j : Int) (hj : 0<j) :
    ∃ s t, RelationalTail.Late (ordinary H0 u v) n s ∧
      RelationalTail.Late (ordinary humpGraph u v) n t ∧ MovingWindow.Near j s t := by
  have g := (PiecewiseCheckedQuotient.quotient_exact base_plan).1
  have h := (PiecewiseCheckedQuotient.quotient_exact hump_plan).1
  obtain ⟨m,q⟩ := NamedContinuity.close_of_agree e hj
  obtain ⟨s,ls⟩ := IntrinsicNamedAddition.self_supplied g u v au uv vb (n+m)
  obtain ⟨t,lt'⟩ := IntrinsicNamedAddition.self_supplied h u v au uv vb (n+m)
  exact ⟨s,t,RelationalTail.lower_cutoff (Nat.le_add_right n m) ls,
    RelationalTail.lower_cutoff (Nat.le_add_right n m) lt',
    q s t (RelationalTail.lower_cutoff (Nat.le_add_left m n) ls)
      (RelationalTail.lower_cutoff (Nat.le_add_left m n) lt')⟩

theorem approximate :
    ApproximateSpokes.Left H0 humpGraph a c ∧ ApproximateSpokes.Right H0 humpGraph c b := by
  constructor
  · intro t at' tc n j hj
    obtain ⟨u,au,ut,p⟩ := cofinal_left t at' tc
    exact ⟨u,au,ut,close_actual (weak au) (TubePatch.smaller ut (weak tc))
      (weak cb) p n j hj⟩
  · intro t ct tb n j hj
    obtain ⟨u,tu,ub,p⟩ := cofinal_right t ct tb
    exact ⟨u,tu,ub,close_actual (weak ac) (TubePatch.smaller ct (weak tu))
      (weak ub) p n j hj⟩

theorem represented_failure :
    ¬Agree (RealWindow.readings H0 a b (CutHost.rat x) (CutHost.rat y))
      (RealWindow.readings humpGraph a b (CutHost.rat x) (CutHost.rat y)) := by
  have g := (PiecewiseCheckedQuotient.quotient_exact base_plan).1
  have h := (PiecewiseCheckedQuotient.quotient_exact hump_plan).1
  have ax : le a x := by change (-1:Int)≤1;decide
  have yb : le y b := by change (2:Int)≤4;decide
  have s := IntrinsicNamedAddition.rational_span ax xy yb
  have p := (IntrinsicNamedAddition.restrict g ax xy yb).2
  have q := (IntrinsicNamedAddition.restrict h ax xy yb).2
  intro e
  exact internal_disagreement (NamedGraph.trans (RealWindow.restriction h.1 h.2 s).1
    (NamedGraph.trans (RealWindow.restriction g.1 g.2 s).1 p e) ⟨q.2,q.1⟩)

#print axioms equal_totals
#print axioms approximate
#print axioms represented_failure
#print axioms base_plan
#print axioms hump_plan
#print axioms all_left
#print axioms all_right_collar
#print axioms internal_disagreement
#print axioms witnessed_failure
end EndpointSpokeObstruction
