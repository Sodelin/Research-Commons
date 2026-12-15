import PacketLatticeRoster
import GaugeJointConvergence0940
set_option autoImplicit false
namespace PiecewiseCheckedQuotient
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open LocalGaugeCancellation (Local)
open RelationalTail (Late Cauchy)
open NamedGraph (Agree constant)
open MovingWindow (Near)
open MixedMesh (stage)
open CutHost (rat)
open EndpointMotion (add)
open AdjacentSplice (Same)
open CompletedPacket (increment)
open Spike.Stack (transV)
variable {P : Value → Value} {a b c x y v : Value} {G H : Graph}

/-- Internal plan stores ordinary exactness obtained by replaying each
    leaf checker, not by assuming a globally compatible gauge. -/
inductive Plan (P : Value → Value) : Graph → Value → Value → Prop
  | leaf {G : Graph} {a b : Value} : Integrates G a b →
      RationalCancellationTransfer.RationalExact G a b (increment P) →
      Plan P G a b
  | join {G H : Graph} {a b c : Value} :
      Plan P G a b → Plan P H b c → Plan P (FreeSeam.glue b G H) a c

theorem integrates (p : Plan P G a b) : Integrates G a b := by
  induction p with
  | leaf g _=>exact g
  | join _ _ l r=>
    exact (OrdinaryFreeSeam.criterion (OrdinaryTag.supply.mp l.1).1
      (OrdinaryTag.supply.mp r.1).1).mpr ⟨l,r⟩

private theorem stage_le {i n : Nat} (h : i≤n) : stage i ≤ stage n := by
  have t : Int.ofNat i ≤ Int.ofNat n := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

private theorem weaken {i n : Nat} (h : i≤n) (p : Sum G (stage n) x y v) : Sum G (stage i) x y v := by
  induction p with
  | leaf s f l r g =>
    refine .leaf s (fun e=>f (tri e (rightScale ((gap _ _).mp (RelationalTail.pos (positive i) e)) (stage_le h)))) l r g
  | join _ _ p q => exact .join p q

private theorem map_sum {k : Int}
    (f : ∀ t w, le x t → le t y → G t w → H t w) (p : Sum G k x y v) : Sum H k x y v := by
  induction p with
  | leaf s e l r g => exact .leaf s e l r (f _ _ l r g)
  | join l r p q =>
    exact .join (p (fun t v z h g=>f t v z (transV h (weak (OrdinaryTag.positive_span r))) g))
      (q (fun t v z h g=>f t v (transV (weak (OrdinaryTag.positive_span l)) z) h g))

private theorem near_add {j : Int} {u v p q : Value}
    (l : Near (2*j) u p) (r : Near (2*j) v q) : Near j (add u v) (add p q) :=
  ⟨CircleCompletion.joinNear l.1 r.1,CircleCompletion.joinNear l.2 r.2⟩

/-- At each precision, construct a single test mesh in the original graph.
    Different leaves (and different precisions) may use different radii. -/
theorem hits (p : Plan P G a b) : ∀ j : Int, 0<j → ∀ n : Nat, ∀ x y,
    le a x → lt x y → le y b → ∃ v, Sum G (stage n) x y v ∧ Near j v (increment P x y) := by
  induction p with
  | @leaf G a b g d =>
    intro j hj n x y ax xy yb
    have f := d x y ax xy yb
    obtain ⟨m,near⟩ := NamedContinuity.close_of_agree f hj
    have dense := (OrdinaryTag.supply.mp g.1).2
    have s := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior dense ax xy yb (fun _ _ _ _ h=>h)⟩
    obtain ⟨v,i,ni,mesh⟩ := s (n+m)
    refine ⟨v,weaken (Nat.le_trans (Nat.le_add_right n m) ni) mesh,?_⟩
    exact near v (increment P x y) ⟨i,Nat.le_trans (Nat.le_add_left m n) ni,mesh⟩
      ⟨m,Nat.le_refl _,rfl⟩
  | @join G H a b c _ _ left right =>
    intro j hj n x y ax xy yc
    by_cases by' : b.v*y.d<y.v*b.d
    · by_cases xb : x.v*b.d<b.v*x.d
      · have hj2 := mulPos (positive 1) hj
        obtain ⟨u,l,nearL⟩ := left (2*j) hj2 n x b ax xb (refl _)
        obtain ⟨v,r,nearR⟩ := right (2*j) hj2 n b y (refl _) by' yc
        have e := LocalGaugeCancellation.splice P x b y
        have p := near_add nearL nearR
        exact ⟨_,.join (map_sum (fun _ _ _ tb h=>.inl ⟨tb,h⟩) l)
          (map_sum (fun _ _ bt _ h=>.inr ⟨bt,h⟩) r),
          fun s=>p.1 (GaugeReplay.carrySep rfl e.symm s),
          fun s=>p.2 (GaugeReplay.carrySep e.symm rfl s)⟩
      obtain ⟨v,r,p⟩ := right j hj n x y (order xb) xy yc
      exact ⟨v,map_sum (fun _ _ xt _ h=>.inr ⟨transV (order xb) xt,h⟩) r,p⟩
    obtain ⟨v,l,p⟩ := left j hj n x y ax xy (order by')
    exact ⟨v,map_sum (fun _ _ _ ty h=>.inl ⟨transV ty (order by'),h⟩) l,p⟩

theorem exact (p : Plan P G a b) :
    RationalCancellationTransfer.RationalExact G a b (increment P) := by
  intro x y ax xy yb
  have g := integrates p
  have span : RealWindow.Span a b (rat x) (rat y) :=
    ⟨fun _ h=>TubePatch.smaller h ax,CutHost.embed.mpr xy,fun _ h=>TubePatch.larger yb h⟩
  let A := ordinary G x y
  let W := constant (increment P x y)
  have embed {n : Nat} {v : Value} (l : Late A n v) :
      Late (RealWindow.readings G a b (rat x) (rat y)) n v := by
    obtain ⟨i,f,t⟩ := l
    obtain ⟨S,r,p⟩ := RealGrid.embed t (positive i) ax yb
    obtain ⟨m,c⟩ := (RealGrid.complete r).2 (stage i) (positive i)
    exact ⟨i,f,S,r,m,fun w e=>⟨c w v e (p m),c v w (p m) e⟩⟩
  have close : ∀ j : Int, 0<j → MetricChart.Close j A W := by
    intro j hj
    have j2 := mulPos (positive 1) hj
    obtain ⟨n,f⟩ := MixedCriterion.law (RealWindow.restriction g.1 g.2 span).2 _ j2
    obtain ⟨v,test,e⟩ := hits p _ j2 n x y ax xy yb
    have vl := embed ⟨n,Nat.le_refl _,test⟩
    refine ⟨n,?_⟩
    rintro u w hu ⟨_,_,hw⟩
    change w=increment P x y at hw
    rw [hw]
    exact TubeAtlas.near_join ⟨f _ _ vl (embed hu),f _ _ (embed hu) vl⟩ e
  constructor <;> intro j hj <;> obtain ⟨n,f⟩ := close j hj
  · exact ⟨n,fun x y hx hy=>(f x y hx hy).2⟩
  · exact ⟨n,fun y x hy hx=>(f x y hx hy).1⟩


open RationalProgram (verify Tree)
open RelationalTail (Family)

def piece (b : Value) (p q : Value → Value) (x : Value) : Value :=
  if x.v*b.d < b.v*x.d then p x else q x

inductive Checked : (Value → Value) → Graph → Value → Value → Prop
  | leaf {a b : Value} (cs ds : List Value) {n : Int} (tree : Tree) : lt a b →
      verify a b tree (.recip n (QuotientPacket.expression ds)) = true →
      Checked (QuotientPacket.val cs ds) (QuotientPacket.slope cs ds) a b
  | join {a b c : Value} {P Q : Value → Value} {G H : Graph} :
      Checked P G a b → Checked Q H b c → Same (P b) (Q b) →
      Checked (piece b P Q) (FreeSeam.glue b G H) a c

private theorem piece_right {P Q : Value → Value} {b x : Value} (h : le b x) :
    piece b P Q x=Q x := if_neg (fun q=>noLt h q)

private theorem piece_left {P Q : Value → Value} {b x : Value}
    (rp : ∀ {x y}, Same x y → Same (P x) (P y))
    (rq : ∀ {x y}, Same x y → Same (Q x) (Q y))
    (s : Same (P b) (Q b)) (h : le x b) : Same (piece b P Q x) (P x) := by
  unfold piece
  by_cases e : x.v*b.d<b.v*x.d
  · rw [if_pos e];exact rfl
  rw [if_neg e]
  have q : Same x b := anti h (order e)
  exact AdjacentSplice.same_trans (rq q) (AdjacentSplice.same_trans s.symm (rp q).symm)

theorem respect {P : Value → Value} (p : Checked P G a b) :
    ∀ {x y}, Same x y → Same (P x) (P y) := by
  induction p with
  | leaf cs ds _ _ _ => exact fun e=>QuotientPacket.val_same cs ds e
  | @join a b c P Q G H _ _ s p q =>
    intro x y e
    by_cases h : x.v*b.d<b.v*x.d
    · have l := weak h
      have r := GaugeReplay.carryLe e rfl l
      exact AdjacentSplice.same_trans (piece_left p q s l)
        (AdjacentSplice.same_trans (p e) ((piece_left p q s r).symm))
    have l := order h
    have r := GaugeReplay.carryLe rfl e l
    rw [piece_right l,piece_right r]
    exact q e

private theorem neg_same {x y : Value} (e : Same x y) : Same (OrientedCut.neg x) (OrientedCut.neg y) := by
  change (-x.v)*y.d=(-y.v)*x.d
  rw [timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,timesComm y.d x.v,timesComm x.d y.v,
    show x.v*y.d=y.v*x.d from e]

private theorem increment_agree {P Q : Value → Value} {x y : Value}
    (e : Same (P x) (Q x)) (f : Same (P y) (Q y)) :
    Same (increment P x y) (increment Q x y) := GaugeReplay.carryAdd f (neg_same e)

private theorem move_exact {P Q : Value → Value}
    (g : RationalCancellationTransfer.RationalExact G a b (increment P))
    (h : ∀ x, le a x → le x b → Same (P x) (Q x)) :
    RationalCancellationTransfer.RationalExact G a b (increment Q) := by
  intro x y ax xy yb
  have e := increment_agree (h x ax (transV (weak xy) yb)) (h y (transV ax (weak xy)) yb)
  have k := g x y ax xy yb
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

theorem plan {P : Value → Value} (p : Checked P G a b) :
    ∀ Q : Value → Value, (∀ x, le a x → le x b → Same (P x) (Q x)) →
      Plan Q G a b := by
  induction p with
  | @leaf a b cs ds n tree ab check =>
    intro Q e
    obtain ⟨_,hn,h⟩ := RationalProgram.sound check
    let p := QuotientPacket.packet cs ds hn (fun x hx=>QuotientPacket.expression_eval ds x ▸ h x hx)
    have t := PacketBothFTC.forward p ab
    have g : Integrates (QuotientPacket.slope cs ds) a b := ⟨t.1,t.2.1⟩
    exact .leaf g (move_exact (DiagonalGauge0935.diagonal_exact (PacketLatticeRoster.checked_quotient cs ds check) g) e)
  | @join a b c P Q G H l r s ihl ihr =>
    intro F f
    have l' := ihl P (fun _ _ _=>rfl)
    have r' := ihr Q (fun _ _ _=>rfl)
    have ab := (OrdinaryTag.supply.mp (integrates l').1).1
    have bc := (OrdinaryTag.supply.mp (integrates r').1).1
    refine .join (ihl F ?_) (ihr F ?_)
    · intro x ax xb
      exact AdjacentSplice.same_trans (piece_left (respect l) (respect r) s xb).symm
        (f x ax (transV xb (weak bc)))
    · intro x bx xc
      have e := piece_right (P:=P) (Q:=Q) bx
      exact e ▸ f x (transV (weak ab) bx) xc

theorem quotient_exact {P : Value → Value} (p : Checked P G a b) :
    Integrates G a b ∧ RationalCancellationTransfer.RationalExact G a b (increment P) := by
  have h := plan p P (fun _ _ _=>rfl)
  exact ⟨integrates h,exact h⟩

theorem represented {P : Value → Value} (p : Checked P G a b)
    {X Y : CutHost.Point} (s : RealWindow.Span a b X Y) :
    Agree (RealWindow.readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) := by
  obtain ⟨g,h⟩ := quotient_exact p
  have e := RationalCancellationTransfer.represented g s h (GaugeJointConvergence0940.joint_cauchy g s h)
  constructor
  · intro j hj
    obtain ⟨n,h⟩ := e.1 j hj
    exact ⟨n,fun x y hx hy=>h x y hx ((RationalCancellationTransfer.difference_late P).mpr hy)⟩
  · intro j hj
    obtain ⟨n,h⟩ := e.2 j hj
    exact ⟨n,fun x y hx hy=>h x y ((RationalCancellationTransfer.difference_late P).mpr hx) hy⟩

open MovingWindow (atom)

def guardTree (a b : Value) : Nat → Tree
  | 0 => .leaf
  | n+1 => .split (RelationalTail.mid a b) (guardTree a (RelationalTail.mid a b) n)
      (guardTree (RelationalTail.mid a b) b n)

def unitDenom : List Value := [atom 1]
def zeroNum : List Value := []
def identityNum : List Value := [atom 0,atom 1]

def kinkValue : Value → Value :=
  piece (atom 0) (QuotientPacket.val zeroNum unitDenom) (QuotientPacket.val identityNum unitDenom)

def kinkGraph : Graph :=
  FreeSeam.glue (atom 0) (QuotientPacket.slope zeroNum unitDenom)
    (QuotientPacket.slope identityNum unitDenom)

theorem kink_plan : Checked kinkValue kinkGraph (atom (-1)) (atom 1) := by
  apply Checked.join (.leaf zeroNum unitDenom (n:=2) (guardTree (atom (-1)) (atom 0) 7)
    (by change (-1:Int)<0;decide) (by decide))
    (.leaf identityNum unitDenom (n:=2) (guardTree (atom 0) (atom 1) 7)
    (by change (0:Int)<1;decide) (by decide))
  unfold Same
  decide

theorem kink_seam : kinkGraph (atom 0) (atom 0) ∧ kinkGraph (atom 0) (atom 1) := by
  refine ⟨.inl ⟨refl _,?_⟩,.inr ⟨refl _,?_⟩⟩ <;> (unfold QuotientPacket.slope Same;decide)

theorem kink_cut : Agree (ordinary kinkGraph (atom (-1)) (atom 1)) (constant (atom 1)) := by
  let a := atom (-1)
  let b := atom 1
  have s : Same (increment kinkValue a b) (atom 1) := by unfold Same;decide
  have e := (quotient_exact kink_plan).2 a b (refl _) (by change (-1:Int)<1;decide) (refl _)
  constructor
  · intro j hj
    obtain ⟨n,h⟩ := e.1 j hj
    refine ⟨n,?_⟩
    rintro v _ hv ⟨_,_,rfl⟩ z
    exact h v _ hv ⟨n,Nat.le_refl _,rfl⟩ (GaugeReplay.carrySep s.symm rfl z)
  · intro j hj
    obtain ⟨n,h⟩ := e.2 j hj
    refine ⟨n,?_⟩
    rintro _ v ⟨_,_,rfl⟩ hv z
    exact h _ v ⟨n,Nat.le_refl _,rfl⟩ hv (GaugeReplay.carrySep rfl s.symm z)

#print axioms kink_plan
#print axioms kink_seam
#print axioms kink_cut
#print axioms respect
#print axioms plan
#print axioms quotient_exact
#print axioms represented
end PiecewiseCheckedQuotient
