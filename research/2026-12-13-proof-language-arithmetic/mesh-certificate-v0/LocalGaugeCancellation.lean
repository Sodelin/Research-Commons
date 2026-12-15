import RationalCancellationTransfer
set_option autoImplicit false
namespace LocalGaugeCancellation
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le area)
open CutAudit (lt)
open AdjacentSplice (Same same_trans delta)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)
open MovingWindow (Near)
open OrdinaryTag (ordinary Sum)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Late Cauchy lower_cutoff Sep)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic
open MixedMesh (stage)
variable {G : Graph} {a b x y z l u v : Value} {j k : Int}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩
  
private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h


private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]

private theorem scaleLe (xy : le x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*u.d) ≤ delta y x * (u.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q

private theorem error (p : 0<j) (g : ¬Sep j l u) : le u (add l (unit p)) := by
  have h := order (fun e => g (weak e))
  unfold le
  dsimp only [add,AdjacentSplice.plus,unit]
  rw [timesSub] at h
  have e := orderJoin h (refl (j*(l.v*u.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at e
  rw [distributeLeft,Int.one_mul]
  simp only [slide,timesComm,switch] at e ⊢
  rw [comm]
  exact e


theorem splice (P : Value → Value) (x y z : Value) :
    Same (add (CompletedPacket.increment P x y) (CompletedPacket.increment P y z)) (CompletedPacket.increment P x z) := by
  unfold CompletedPacket.increment
  rw [sym (P y) (neg (P x)),exchange,sym (neg (P x)) (P z),←assoc,
    sym (add (P z) (neg (P x))) (P y)]
  exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel _ _


def Local (P : Value → Value) (a b : Value) (j : Int) (t v : Value) (m : Nat) :=
  ∀ x y, le a x → lt x y → le y b → le x t → le t y →
    Near (stage m) x t → Near (stage m) t y →
    ∃ c, Same (area x y c) (CompletedPacket.increment P x y) ∧ Near j c v

-- Values allowed at a tag may have different local radii. No common
-- radius, tag-choice function or guarantee about all ordinary fine grids.
inductive Mesh (G : Graph) (R : Value → Value → Nat → Prop) (k : Int) : Value → Value → Value → Prop
  | leaf {x y t v : Value} {m : Nat} : lt x y → (¬RelationalTail.Sep k x y) →
      le x t → le t y → G t v → R t v m → Near (stage m) x t → Near (stage m) t y →
      Mesh G R k x y (area x y v)
  | join {x y z u v : Value} : Mesh G R k x y u → Mesh G R k y z v →
      Mesh G R k x z (add u v)

private theorem ordinary_mesh {R : Value → Value → Nat → Prop} (p : Mesh G R k x y v) :
    Sum G k x y v := by
  induction p with
  | leaf h w l r t _ _ _ => exact .leaf h w l r t
  | join _ _ p q => exact .join p q

theorem allowance (P : Value → Value) (hj : 0<j) {R : Value → Value → Nat → Prop}
    (sound : ∀ t w m, R t w m → Local P a b j t w m)
    (p : Mesh G R k x y v) (ax : le a x) (yb : le y b) :
    le v (add (CompletedPacket.increment P x y) (area x y (unit hj))) ∧
    le (CompletedPacket.increment P x y) (add v (area x y (unit hj))) := by
  induction p with
  | @leaf x y t w m xy fine xt ty tag r p q =>
    obtain ⟨c,s,near⟩ := sound _ _ _ r x y ax xy yb xt ty p q
    have r₁ := scaleLe (weak xy) (error hj near.1)
    have r₂ := scaleLe (weak xy) (error hj near.2)
    have eq := GaugeLedger.linear x y c (unit hj)
    have er := GaugeReplay.carryAdd s (show Same (area x y (unit hj)) _ from rfl)
    have eq' := GaugeLedger.linear x y w (unit hj)
    exact ⟨GaugeReplay.carryLe rfl (same_trans eq er) r₁,GaugeReplay.carryLe s eq' r₂⟩
  | @join x y z l r g h ih jh =>
    have L := ih ax (trans (weak (OrdinaryTag.positive_span (ordinary_mesh h))) yb)
    have R := jh (trans ax (weak (OrdinaryTag.positive_span (ordinary_mesh g)))) yb
    have E := GaugeLedger.telescope x y z (unit hj)
    have H := splice P x y z
    have B := both L.1 R.1
    have C := both L.2 R.2
    rw [exchange] at B C
    exact ⟨GaugeReplay.carryLe rfl (GaugeReplay.carryAdd H E) B,
      GaugeReplay.carryLe H (GaugeReplay.carryAdd rfl E) C⟩

def Covered (G : Graph) (P : Value → Value) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∀ x y, le a x → lt x y → le y b →
    ∃ v, Mesh G (Local P a b j) (stage n) x y v

theorem exact (P : Value → Value) (g : Integrates G a b) (cover : Covered G P a b) :
    RationalCancellationTransfer.RationalExact G a b (CompletedPacket.increment P) := by
  intro x y ax xy yb
  have d := (OrdinaryTag.supply.mp g.1).2
  let A := ordinary G x y
  let W := constant (CompletedPacket.increment P x y)
  have s : RelationalTail.Supply A :=
    OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ h=>h)⟩
  have span : RealWindow.Span a b (CutHost.rat x) (CutHost.rat y) :=
    ⟨fun _ h=>TubePatch.smaller h ax,CutHost.embed.mpr xy,fun _ h=>TubePatch.larger yb h⟩
  have emb {n : Nat} {v : Value} (l : Late A n v) :
      Late (RealWindow.readings G a b (CutHost.rat x) (CutHost.rat y)) n v := by
    obtain ⟨i,f,t⟩ := l
    obtain ⟨S,r,p⟩ := RealGrid.embed t (positive i) ax yb
    obtain ⟨m,c⟩ := (RealGrid.complete r).2 (stage i) (positive i)
    exact ⟨i,f,S,r,m,fun w e=>⟨c w v e (p m),c v w (p m) e⟩⟩
  have cc : Cauchy A := by
    intro k hk
    obtain ⟨i,h⟩ := MixedCriterion.law (RealWindow.restriction g.1 g.2 span).2 k hk
    exact ⟨i,fun v w hv hw=>h v w (emb hv) (emb hw)⟩
  have close : ∀ k : Int, 0<k → MetricChart.Close k A W := by
    intro k hk
    have h2 := mulPos (positive 1) hk
    obtain ⟨i,q⟩ := cc _ h2
    obtain ⟨M,hM,bnd⟩ := CubicTiltFTC.major a b
    let j := (2*k)*(M+M)+1
    have hj : 0<j := tri (mulPos h2 (tri hM (FiniteModulusSum.int_sum M M hM hM).1))
      (weak (show (2*k)*(M+M)<j from refl _))
    obtain ⟨v,r⟩ := cover _ hj i x y ax xy yb
    have lr : Late A i v := ⟨i,Nat.le_refl _,ordinary_mesh r⟩
    have est := allowance P hj (fun _ _ _ h=>h) r ax yb
    have big := PacketMeshExact.width_budget h2 (bnd x ⟨ax,trans (weak xy) yb⟩)
      (bnd y ⟨trans ax (weak xy),yb⟩)
    have near : Near (2*k) v (CompletedPacket.increment P x y) :=
      ⟨GaugeLedger.small h2 hj big est.2,GaugeLedger.small h2 hj big est.1⟩
    refine ⟨i,?_⟩
    rintro u w hu ⟨_,_,hw⟩
    change w=CompletedPacket.increment P x y at hw
    rw [hw]
    exact TubeAtlas.near_join ⟨q _ _ lr hu,q _ _ hu lr⟩ near
  constructor <;> intro k hk <;> obtain ⟨i,f⟩ := close k hk
  · exact ⟨i,fun x y hx hy=>(f x y hx hy).2⟩
  · exact ⟨i,fun y x hy hx=>(f x y hx hy).1⟩

theorem represented_recovery (P : Value → Value) (g : Integrates G a b)
    (cover : Covered G P a b) {X Y : CutHost.Point} (s : RealWindow.Span a b X Y)
    (cx : Cauchy (RationalCancellationTransfer.image P a b X))
    (cy : Cauchy (RationalCancellationTransfer.image P a b Y)) :
    Agree (RealWindow.readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) :=
  RationalCancellationTransfer.endpoint P g s (exact P g cover) cx cy

#print axioms represented_recovery
#print axioms exact
#print axioms splice
#print axioms allowance
end LocalGaugeCancellation
