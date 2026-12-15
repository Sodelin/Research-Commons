import RationalOrdinateRepair
set_option autoImplicit false
namespace PrimitiveEndpointCauchy
open ModulusZone (Value)
open CutHost (Point)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open MovingWindow (Near)
open AdjacentSplice (Same)
open ClosureTag (Inside)
open RealWindow (Span)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Late Cauchy lower_cutoff)
open CompletedLocalGauge (PrimitiveLaw)
open RationalOrdinateRepair (RationalSamples)
open NamedWindowTransfer (restrict)
open RationalCancellationTransfer (image)
variable {P : Value → Value} {a b p q x y : Value} {T V : Point} {G : RationalDensity.Graph}

def LocalContinuity (P : Value → Value) (a b : Value) (T : Point) :=
  ∃ p q M, T.L p ∧ T.U q ∧ 0<M ∧
    ∀ k : Int, 0<k → ∀ x y, le a x → le x b → le a y → le y b →
      lt p x → lt x q → lt p y → lt y q → Near (k*M) x y → Near k (P x) (P y)

private theorem carry {k : Int} {x y z : Value} (e : Same x y) (p : Near k x z) : Near k y z :=
  ⟨fun q=>p.1 (GaugeReplay.carrySep e.symm rfl q),fun q=>p.2 (GaugeReplay.carrySep rfl e.symm q)⟩

theorem local_continuity (ab : lt a b) (h : PrimitiveLaw P a b T V) :
    LocalContinuity P a b T := by
  obtain ⟨l,vl⟩ := V.left
  obtain ⟨u,vu⟩ := V.right
  obtain ⟨p,q,tp,tq,f⟩ := h l u vl vu
  obtain ⟨M,hM,bnd⟩ := CubicTiltFTC.major l u
  have separated : ∀ (k : Int), 0<k → ∀ x y, le a x → lt x y → le y b → lt p x → lt y q →
      Near (k*M) x y → Near k (P x) (P y) := by
    intro j hj x y ax xy yb px yq r
    obtain ⟨c,s,l,u⟩ := f x y ax xy yb px yq
    exact RateContinuity.pull hj s (bnd c ⟨l,u⟩) r
  have apart : ∀ (k : Int), 0<k → ∀ x y, le a x → le x b → le a y → le y b →
      lt p x → lt x q → lt p y → lt y q → (lt x y ∨ lt y x) →
      Near (k*M) x y → Near k (P x) (P y) := by
    intro k hk x y ax xb ay yb px xq py yq e r
    cases e with
    | inl e => exact separated k hk x y ax e yb px yq r
    | inr e =>
      obtain ⟨u,v⟩ := separated k hk y x ay e xb py xq ⟨r.2,r.1⟩
      exact ⟨v,u⟩
  refine ⟨p,q,M,tp,tq,hM,?_⟩
  intro k hk x y ax xb ay yb px xq py yq n
  by_cases a' : x.v*y.d<y.v*x.d
  · exact apart k hk x y ax xb ay yb px xq py yq (.inl a') n
  by_cases b' : y.v*x.d<x.v*y.d
  · exact apart k hk x y ax xb ay yb px xq py yq (.inr b') n
  have xy : Same x y := anti (order b') (order a')
  have ht := mulPos (positive 1) hk
  obtain ⟨m,e⟩ := oneRep (mulPos ht hM)
  change (2*k)*M=MixedMesh.stage m at e
  obtain ⟨A,B,aA,AB,Bb,pA,Bq,Ax,xB,na,nb⟩ :=
    RationalOrdinateRepair.probe ab ax xb px xq m
  have aq : lt A q := TubePatch.smaller (TubePatch.smaller AB (refl _)) (weak Bq)
  have pb : lt p B := TubePatch.larger (weak pA) AB
  have Ab : le A b := Spike.Stack.transV (weak AB) Bb
  have aB : le a B := Spike.Stack.transV aA (weak AB)
  have use (z : Value) (az : le a z) (zb : le z b) (pz : lt p z) (zq : lt z q)
      (r : lt x z ∨ lt z x) (w : Near ((2*k)*M) x z) : Near k (P x) (P y) := by
    have xr := apart _ ht x z ax xb az zb px xq pz zq r w
    have ry : lt y z ∨ lt z y := r.elim
      (fun h=>.inl (GaugeReplay.carryLt xy rfl h)) (fun h=>.inr (GaugeReplay.carryLt rfl xy h))
    have yr := apart _ ht y z ay yb az zb py yq pz zq ry (carry xy w)
    exact TubeAtlas.near_join xr ⟨yr.2,yr.1⟩
  by_cases z : x.v*B.d<B.v*x.d
  · exact use B aB Bb pb Bq (.inl z) (e ▸ nb)
  have xa : lt A x := TubePatch.smaller AB (order z)
  exact use A aA Ab pA aq (.inr xa) (e ▸ ⟨na.2,na.1⟩)

theorem convergence (h : LocalContinuity P a b T) : Cauchy (image P a b T) := by
  obtain ⟨p,q,M,tp,tq,hM,f⟩ := h
  obtain ⟨i,low⟩ := RealGrid.left tp
  obtain ⟨j,high⟩ := RealGrid.right tq
  intro k hk
  obtain ⟨n,ct⟩ := (RealGrid.ready T).2 (k*M) (mulPos hk hM)
  refine ⟨(i+j)+n,?_⟩
  rintro _ _ ⟨l,hl,x,⟨gx,ax,xb⟩,rfl⟩ ⟨r,hr,y,⟨gy,ay,yb⟩,rfl⟩ bad
  have x' : Late (RealGrid.guess T) ((i+j)+n) x := ⟨l,hl,gx⟩
  have y' : Late (RealGrid.guess T) ((i+j)+n) y := ⟨r,hr,gy⟩
  have lo := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_right (i+j) n)
  have hi := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_right (i+j) n)
  have xn := lower_cutoff (Nat.le_add_left n (i+j)) x'
  have yn := lower_cutoff (Nat.le_add_left n (i+j)) y'
  exact (f k hk x y ax xb ay yb (low x (lower_cutoff lo x')) (high x (lower_cutoff hi x'))
    (low y (lower_cutoff lo y')) (high y (lower_cutoff hi y')) ⟨ct _ _ yn xn,ct _ _ xn yn⟩).2 bad

theorem represented (g : Integrates G a b) (h : RationalSamples G P a b)
    (p : ∀ T, Inside a b T → ∃ V, PrimitiveLaw P a b T V) (bar : GaugeBar.Bar a b)
    {X Y : Point} (s : Span a b X Y) :
    NamedGraph.Agree (RealWindow.readings G a b X Y)
      (PrimitiveIncrement.difference (image P a b Y) (image P a b X)) := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  have x : Inside a b X :=
    ⟨s.1,fun q bq=>CutHost.right.mp (CutHost.trans s.2.1 (CutHost.right.mpr (s.2.2 q bq)))⟩
  have y : Inside a b Y :=
    ⟨fun q qa=>CutHost.left.mp (CutHost.trans (CutHost.left.mpr (s.1 q qa)) s.2.1),s.2.2⟩
  obtain ⟨_,hx⟩ := p X x
  obtain ⟨_,hy⟩ := p Y y
  exact RationalOrdinateRepair.represented g h p bar s
    (convergence (local_continuity ab hx)) (convergence (local_continuity ab hy))

private theorem sep_of_lt {v w : Value} (h : lt v w) : RelationalTail.Sep (v.d*w.d) v w := by
  have q := scale (mulPos v.pos w.pos) (show 1≤w.v*v.d-v.v*w.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at q
  exact q

/-- Well-definedness on rational aliases is itself forced by the local
    primitive law, including endpoints, rather than assumed separately. -/
theorem rational_respect (ab : lt a b) (ax : le a x) (xb : le x b) (e : Same x y)
    {V : Point} (h : PrimitiveLaw P a b (CutHost.rat x) V) : Same (P x) (P y) := by
  obtain ⟨p,q,M,tp,tq,hM,f⟩ := local_continuity ab h
  have near (k : Int) (hk : 0<k) : Near k (P x) (P y) := by
    have kk := mulPos hk hM
    have nn : Near (k*M) x x :=
      let h := fun h=>noLt (refl _) (RelationalTail.pos kk h);⟨h,h⟩
    have px : lt p x := tp
    have xq : lt x q := tq
    exact f k hk x y ax xb (GaugeReplay.carryLe rfl e ax) (GaugeReplay.carryLe e rfl xb)
      px xq (GaugeReplay.carryLt rfl e px) (GaugeReplay.carryLt e rfl xq) (carry e nn |> fun h=>⟨h.2,h.1⟩)
  apply anti
  · apply order
    intro bad
    exact (near _ (mulPos (P y).pos (P x).pos)).2 (sep_of_lt bad)
  · apply order
    intro bad
    exact (near _ (mulPos (P x).pos (P y).pos)).1 (sep_of_lt bad)

#print axioms rational_respect
#print axioms local_continuity
#print axioms convergence
#print axioms represented
end PrimitiveEndpointCauchy
