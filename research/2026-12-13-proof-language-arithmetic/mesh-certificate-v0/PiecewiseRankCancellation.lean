import CompactLocalGauge
set_option autoImplicit false
namespace PiecewiseRankCancellation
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

inductive Plan (P : Value → Value) : Graph → Value → Value → Prop
  | leaf {G : Graph} {a b : Value} : Integrates G a b →
      (∀ j : Int, 0<j → ∃ m : Nat, Dense (fun t v=>G t v ∧ Local P a b j t v m) a b) →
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
    have f := CompactLocalGauge.dense_exact P g d x y ax xy yb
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

theorem represented (p : Plan P G a b) {X Y : CutHost.Point} (s : RealWindow.Span a b X Y)
    (cx : Cauchy (RationalCancellationTransfer.image P a b X))
    (cy : Cauchy (RationalCancellationTransfer.image P a b Y)) :
    Agree (RealWindow.readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) :=
  RationalCancellationTransfer.endpoint P (integrates p) s (exact p) cx cy

#print axioms integrates
#print axioms hits
#print axioms exact
#print axioms represented
end PiecewiseRankCancellation
