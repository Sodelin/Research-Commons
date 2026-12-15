import VariableAnchorRecovery
set_option autoImplicit false
namespace TolerantAnchorRecovery
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Late lower_cutoff Sep)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open MovingWindow (Near)
open MetricChart (Close)
open CutHost (Point)
open RealWindow (Span readings)
open NamedWindowTransfer (restrict projected)
open NamedCompletedSeams (completed Anchor)
open MixedMesh (stage)
open EndpointMotion (add)
open NamedGraph (Agree)
variable {a b : Value} {G H : Graph} {X Y : Point} {D : Value → Prop}

def four (j : Int) := 2*(2*j)
private theorem hp (j : Int) (h : 0<j) : 0<2*j := mulPos (positive 1) h
private theorem leDouble {j : Int} (h : 0<j) : j≤2*j := by
  rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  exact (FiniteModulusSum.int_sum j j h h).1
private theorem symNear {j : Int} {x y : Value} (h : Near j x y) : Near j y x := ⟨h.2,h.1⟩

theorem three {j : Int} (hj : 0<j) {v w x y : Value}
    (p : Near (four j) v w) (q : Near (four j) w x) (r : Near (four j) x y) : Near j v y :=
  TubeAtlas.near_join (TubeAtlas.near_join p q)
    (FiniteModulusSum.monotone (hp j hj) (leDouble (hp j hj)) r)

theorem close_often {L R : Family} (c : Cauchy L) (d : Cauchy R) (j : Int) (hj : 0<j)
    (w : ∀ n, ∃ x y, Late L n x ∧ Late R n y ∧ Near (four j) x y) : Close j L R := by
  have h := hp _ (hp j hj)
  obtain ⟨i,ci⟩ := c _ h
  obtain ⟨k,ck⟩ := d _ h
  obtain ⟨x,y,l,r,p⟩ := w (i+k)
  have l' := lower_cutoff (Nat.le_add_right i k) l
  have r' := lower_cutoff (Nat.le_add_left k i) r
  refine ⟨i+k,?_⟩
  intro v z lv lz
  have vi := lower_cutoff (Nat.le_add_right i k) lv
  have zk := lower_cutoff (Nat.le_add_left k i) lz
  exact three hj ⟨ci x v l' vi,ci v x vi l'⟩ p ⟨ck z y zk r',ck y z r' zk⟩

theorem probe (ab : lt a b) (d : DensePrefixes.DenseSites D a b) {T : Point}
    (s : Supply (restrict a b T)) (n : Nat) :
    ∃ z, Late (restrict a b T) n z ∧ lt a z ∧ lt z b ∧ D z := by
  obtain ⟨_,l,u,tl,tu,fine,_,_⟩ := ClosureTag.exists_estimate T (positive n)
  obtain ⟨i,f⟩ := RealGrid.left tl
  obtain ⟨j,g⟩ := RealGrid.right tu
  obtain ⟨v,p,av,vb⟩ := TwoEndpointAgreement.strict_probe ab s (i+j)
  have lv := f _ (lower_cutoff (Nat.le_add_right i j) (projected p))
  have vu := g _ (lower_cutoff (Nat.le_add_left j i) (projected p))
  obtain ⟨l',ll,al,lt'⟩ : ∃ l', le l l' ∧ le a l' ∧ lt l' v := by
    by_cases z : l.v*a.d<a.v*l.d
    · exact ⟨a,weak z,refl _,av⟩
    · exact ⟨l,refl _,order z,lv⟩
  obtain ⟨u',uu,ub,tu'⟩ : ∃ u', le u' u ∧ le u' b ∧ lt v u' := by
    by_cases z : b.v*u.d<u.v*b.d
    · exact ⟨b,weak z,refl _,vb⟩
    · exact ⟨u,refl _,order z,vu⟩
  obtain ⟨z,az,zb,lz,zu,dz⟩ := d v l' u' (weak av) (weak vb) lt' tu'
  exact ⟨z,⟨n,Nat.le_refl _,⟨l,u,tl,tu,fine,weak (TubePatch.larger ll lz),
    weak (TubePatch.smaller zu uu)⟩,az,zb⟩,TubePatch.larger al lz,TubePatch.smaller zu ub,dz⟩

def PairBudget (D : Value → Prop) (G H : Graph) (a b : Value) (j : Int) :=
  ∀ x y, lt a x → lt x y → lt y b → D x → D y → Close j (ordinary G x y) (ordinary H x y)

theorem represented_at (g : Integrates G a b) (h : Integrates H a b)
    (d : DensePrefixes.DenseSites D a b) (s : Span a b X Y) (j : Int) (hj : 0<j)
    (p : PairBudget D G H a b (four (four j))) :
    Close j (readings G a b X Y) (readings H a b X Y) := by
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have sG := NamedCompletedSeams.supply g eg sg s
  have sH := NamedCompletedSeams.supply h eh sh s
  have cg := NamedCompletedSeams.cauchy g eg sg s
  have ch := NamedCompletedSeams.cauchy h eh sh s
  have h4 := hp _ (hp j hj)
  have ab := (OrdinaryTag.supply.mp g.1).1
  have t : Close (four j) (completed a b X Y (ordinary G)) (completed a b X Y (ordinary H)) := by
    apply close_often cg ch _ h4
    intro n
    obtain ⟨z,xz,zy⟩ := s.2.1
    obtain ⟨k,lk⟩ := RealGrid.right xz
    obtain ⟨l,rl⟩ := RealGrid.left zy
    obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 s
    let m := n+(k+l)
    obtain ⟨x,hx,ax,_,dx⟩ := probe ab d sx m
    obtain ⟨y,hy,_,yb,dy⟩ := probe ab d sy m
    have km := Nat.le_trans (Nat.le_add_right k l) (Nat.le_add_left (k+l) n)
    have lm := Nat.le_trans (Nat.le_add_left l k) (Nat.le_add_left (k+l) n)
    have xy := TubePatch.smaller (lk _ (lower_cutoff km (projected hx)))
      (weak (rl _ (lower_cutoff lm (projected hy))))
    have G' := (IntrinsicNamedAddition.restrict g (weak ax) xy (weak yb)).1
    have H' := (IntrinsicNamedAddition.restrict h (weak ax) xy (weak yb)).1
    obtain ⟨q,ctl⟩ := p x y ax xy yb dx dy
    obtain ⟨i,ic⟩ := MixedCriterion.law G'.2 (stage n) (positive n)
    obtain ⟨r,rc⟩ := MixedCriterion.law H'.2 (stage n) (positive n)
    obtain ⟨v,pv⟩ := G'.1 ((i+r)+q)
    obtain ⟨w,pw⟩ := H'.1 ((i+r)+q)
    have il := Nat.le_trans (Nat.le_add_right i r) (Nat.le_add_right _ q)
    have rl := Nat.le_trans (Nat.le_add_left r i) (Nat.le_add_right _ q)
    have ql := Nat.le_add_left q (i+r)
    have av : Anchor (stage n) (ordinary G x y) v :=
      ⟨i,fun z h=>⟨ic z v h (lower_cutoff il pv),ic v z (lower_cutoff il pv) h⟩⟩
    have aw : Anchor (stage n) (ordinary H x y) w :=
      ⟨r,fun z h=>⟨rc z w h (lower_cutoff rl pw),rc w z (lower_cutoff rl pw) h⟩⟩
    have nm := Nat.le_add_right n (k+l)
    exact ⟨v,w,⟨n,Nat.le_refl _,x,y,lower_cutoff nm hx,lower_cutoff nm hy,xy,av⟩,
      ⟨n,Nat.le_refl _,x,y,lower_cutoff nm hx,lower_cutoff nm hy,xy,aw⟩,
      ctl _ _ (lower_cutoff ql pv) (lower_cutoff ql pw)⟩
  obtain ⟨m,c⟩ := t
  obtain ⟨i,ig⟩ := NamedContinuity.close_of_agree (NamedCompletedSeams.agreement g eg sg s) h4
  obtain ⟨k,ih⟩ := NamedContinuity.close_of_agree (NamedCompletedSeams.agreement h eh sh s) h4
  obtain ⟨v,vg⟩ := sG ((i+k)+m)
  obtain ⟨w,wh⟩ := sH ((i+k)+m)
  have im := Nat.le_trans (Nat.le_add_right i k) (Nat.le_add_right _ m)
  have km := Nat.le_trans (Nat.le_add_left k i) (Nat.le_add_right _ m)
  have mm := Nat.le_add_left m (i+k)
  refine ⟨(i+k)+m,?_⟩
  intro x y hx hy
  exact three hj (ig x v (lower_cutoff im hx) (lower_cutoff im vg))
    (c v w (lower_cutoff mm vg) (lower_cutoff mm wh))
    (symNear (ih y w (lower_cutoff km hy) (lower_cutoff km wh)))

private theorem near_add {j : Int} {x y u v : Value}
    (e : Near (2*j) x y) (f : Near (2*j) u v) : Near j (add x u) (add y v) := by
  have side {x y u v : Value} (e : ¬Sep (2*j) x y) (f : ¬Sep (2*j) u v) :
      ¬Sep j (add x u) (add y v) := by
    intro h
    cases RelationalTail.split h (add y u) with
    | inl q => exact e ((FamilyFTC.shiftSep _ _ _ _).mp q)
    | inr q =>
      rw [Spike.Stack.symV y u,Spike.Stack.symV y v] at q
      exact f ((FamilyFTC.shiftSep _ _ _ _).mp q)
  exact ⟨side e.1 f.1,side e.2 f.2⟩

theorem close_difference {W L U V : Family} {j : Int}
    (w : Close (2*j) W U) (l : Close (2*j) L V) :
    Close j (PrimitiveIncrement.difference W L) (PrimitiveIncrement.difference U V) := by
  obtain ⟨i,p⟩ := w
  obtain ⟨k,q⟩ := l
  refine ⟨i+k,?_⟩
  intro x y hx hy
  obtain ⟨a,b,ha,hb,rfl⟩ := PrimitiveIncrement.late.mp hx
  obtain ⟨c,d,hc,hd,rfl⟩ := PrimitiveIncrement.late.mp hy
  have f := q b d (lower_cutoff (Nat.le_add_left k i) hb) (lower_cutoff (Nat.le_add_left k i) hd)
  exact near_add (p a c (lower_cutoff (Nat.le_add_right i k) ha) (lower_cutoff (Nat.le_add_right i k) hc))
    ⟨fun e=>f.2 (OrientedCut.reflected.mp e),fun e=>f.1 (OrientedCut.reflected.mp e)⟩

theorem rational_difference (g : Integrates G a b) {x y : Value}
    (ax : lt a x) (xy : lt x y) (yb : le y b) :
    Agree (PrimitiveIncrement.difference (ordinary G a y) (ordinary G a x)) (ordinary G x y) := by
  have xb := Spike.Stack.transV (weak xy) yb
  have ay := TubePatch.smaller ax (weak xy)
  have l := (IntrinsicNamedAddition.restrict g (refl _) ax xb).1
  have r := (IntrinsicNamedAddition.restrict g (weak ax) xy yb).1
  have w := (IntrinsicNamedAddition.restrict g (refl _) ay yb).1
  have e : MovingSeam.Exact (ordinary G a x) (ordinary G x y) (ordinary G a y) := by
    intro n
    obtain ⟨u,p⟩ := OrdinaryTag.make ax (OrdinaryTag.supply.mp l.1).2 (stage n)
    obtain ⟨v,q⟩ := OrdinaryTag.make xy (OrdinaryTag.supply.mp r.1).2 (stage n)
    exact ⟨u,v,⟨n,Nat.le_refl _,p⟩,⟨n,Nat.le_refl _,q⟩,⟨n,Nat.le_refl _,.join p q⟩⟩
  exact (PrimitiveIncrement.exact_increment e (MixedCriterion.law l.2)
    (MixedCriterion.law r.2) (MixedCriterion.law w.2)).2.2

def PrefixBudget (D : Value → Prop) (G H : Graph) (a b : Value) (j : Int) :=
  ∀ x, lt a x → lt x b → D x → Close j (ordinary G a x) (ordinary H a x)

theorem prefix_to_pair (g : Integrates G a b) (h : Integrates H a b) (j : Int) (hj : 0<j)
    (p : PrefixBudget D G H a b (2*four j)) : PairBudget D G H a b j := by
  intro x y ax xy yb dx dy
  have ay := TubePatch.smaller ax (weak xy)
  have xb := TubePatch.smaller xy (weak yb)
  have z := close_difference (p y ay yb dy) (p x ax xb dx)
  have h4 := hp _ (hp j hj)
  have ag := rational_difference g ax xy (weak yb)
  have ah := rational_difference h ax xy (weak yb)
  obtain ⟨m,c⟩ := z
  obtain ⟨i,ig⟩ := NamedContinuity.close_of_agree ag h4
  obtain ⟨k,ih⟩ := NamedContinuity.close_of_agree ah h4
  have sup (U : Graph) (p : Integrates U a b) :=
    PrimitiveIncrement.supply (IntrinsicNamedAddition.self_supplied p a y (refl _) ay (weak yb))
      (IntrinsicNamedAddition.self_supplied p a x (refl _) ax (weak xb))
  obtain ⟨v,vg⟩ := sup G g ((i+k)+m)
  obtain ⟨w,wh⟩ := sup H h ((i+k)+m)
  have im := Nat.le_trans (Nat.le_add_right i k) (Nat.le_add_right _ m)
  have km := Nat.le_trans (Nat.le_add_left k i) (Nat.le_add_right _ m)
  have mm := Nat.le_add_left m (i+k)
  refine ⟨(i+k)+m,?_⟩
  intro x' y' hx hy
  exact three hj (symNear (ig v x' (lower_cutoff im vg) (lower_cutoff im hx)))
    (c v w (lower_cutoff mm vg) (lower_cutoff mm wh))
    (ih w y' (lower_cutoff km wh) (lower_cutoff km hy))

theorem from_prefixes (g : Integrates G a b) (h : Integrates H a b)
    (d : DensePrefixes.DenseSites D a b) (s : Span a b X Y) (j : Int) (hj : 0<j)
    (p : PrefixBudget D G H a b (2*four (four (four j)))) :
    Close j (readings G a b X Y) (readings H a b X Y) :=
  represented_at g h d s j hj (prefix_to_pair g h _ (hp _ (hp _ (hp _ (hp j hj)))) p)

#print axioms close_difference
#print axioms rational_difference
#print axioms prefix_to_pair
#print axioms from_prefixes
#print axioms three
#print axioms close_often
#print axioms probe
#print axioms represented_at
end TolerantAnchorRecovery
