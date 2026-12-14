import CutSub
set_option autoImplicit false
namespace CutHost
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Late lower_cutoff Sep mid)
open AnchoredMean (Up)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open HostLimit (Translation Tends)

variable {X Y Z : Point} {F G : Family} {k : Int} {l y x : Value}

theorem margin (s : Supply F) (t : Supply G) (c : Cauchy F) (d : Cauchy G)
    (h : Represents F X) (g : Represents G Y) : less X Y ↔ Up F G := by
  constructor
  · rintro ⟨p,u,v⟩
    obtain ⟨k,hk,n,f⟩ := (h p).2.mpr u
    obtain ⟨j,hj,m,r⟩ := (g p).1.mpr v
    exact ⟨k,hk,n+m,fun x y a b => CutMesh.right hk
      (weak (RelationalTail.pos hj (r y (lower_cutoff (Nat.le_add_left _ _) b))))
      (f x (lower_cutoff (Nat.le_add_right _ _) a))⟩
  rintro ⟨k,hk,n,f⟩
  have big := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨i,v⟩ := c _ big
  obtain ⟨j,w⟩ := d _ big
  obtain ⟨x,a⟩ := s (n+i)
  obtain ⟨y,b⟩ := t (n+j)
  have gaps := RelationalTail.halve (f x y (lower_cutoff (Nat.le_add_right _ _) a)
    (lower_cutoff (Nat.le_add_right _ _) b))
  refine ⟨mid x y,(h _).2.mp ⟨_,big,i,?_⟩,(g _).1.mp ⟨_,big,j,?_⟩⟩
  · intro z e
    exact (RelationalTail.split gaps.1 z).resolve_left
      (v z x e (lower_cutoff (Nat.le_add_left _ _) a))
  intro z e
  exact (RelationalTail.split gaps.2 z).resolve_right
    (w y z (lower_cutoff (Nat.le_add_left _ _) b) e)

private theorem delta (l y x : Value) :
    (add y (neg x)).v*l.d-l.v*(add y (neg x)).d =
    y.v*(add l x).d-(add l x).v*y.d := by
  dsimp only [add,AdjacentSplice.plus,OrientedCut.neg]
  rw [timesComm (-x.v),timesNeg,←Int.sub_eq_add_neg,subTimes,distributeLeft,
    Int.sub_eq_add_neg (a:=y.v*x.d*l.d - _),Int.sub_eq_add_neg (a:=y.v*(_*_)),
    Int.sub_eq_add_neg,flipSum,asc,comm (-(_*_*_))]
  apply anti <;> simp only [slide,timesComm,switch,asc,comm] <;> exact refl _

private theorem denominator (l y x : Value) :
    l.d*(add y (neg x)).d=(add l x).d*y.d := by
  dsimp only [add,AdjacentSplice.plus,OrientedCut.neg]
  rw [slide,timesComm x.d y.d]

theorem moveL : Sep k l (add y (neg x)) ↔ Sep k (add l x) y := by
  unfold RelationalTail.Sep
  rw [denominator,delta]

theorem moveU : Sep k (add y (neg x)) l ↔ Sep k y (add l x) := by
  unfold RelationalTail.Sep
  rw [timesComm _ l.d,denominator,timesComm y.d,←diff,delta,diff]

#print axioms margin
#print axioms moveL
#print axioms moveU

def total (F G : Family) := difference F (OrientedCut.reverse G)

theorem total_late {n : Nat} {z : Value} :
    Late (total F G) n z ↔ ∃ x y,Late F n x ∧ Late G n y ∧ z = add x y := by
  constructor
  · intro h
    obtain ⟨x,w,a,b,rfl⟩ := PrimitiveIncrement.late.mp h
    obtain ⟨y,j,rfl⟩ := OrientedCut.late.mp b
    exact ⟨x,y,a,j,by rw [OrientedCut.involution]⟩
  rintro ⟨x,y,a,b,rfl⟩
  exact PrimitiveIncrement.late.mpr ⟨x,neg y,a,OrientedCut.late.mpr ⟨y,b,rfl⟩,
    by rw [OrientedCut.involution]⟩

private theorem sym (a b : Value) : add a b=add b a := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

theorem swap {n : Nat} {z : Value} (h : Late (total F G) n z) : Late (total G F) n z := by
  obtain ⟨x,y,a,b,rfl⟩ := total_late.mp h
  exact total_late.mpr ⟨y,x,b,a,sym x y⟩

def plus (X Y : Point) : Point :=
  value (CleanCut.cut
    (PrimitiveIncrement.supply (name_exact X).1 (OrientedCut.supply (name_exact Y).1))
    (PrimitiveIncrement.below (name_exact X).2.1 (OrientedCut.cauchy (name_exact Y).2.1)))

private theorem lower_sub :
    less X (sub Y Z) ↔ Up (name X) (difference (name Y) (name Z)) :=
  margin (name_exact X).1 (PrimitiveIncrement.supply (name_exact Y).1 (name_exact Z).1)
    (name_exact X).2.1 (PrimitiveIncrement.below (name_exact Y).2.1 (name_exact Z).2.1)
    (name_exact X).2.2 (fun _ => ⟨Iff.rfl,Iff.rfl⟩)

private theorem upper_sub :
    less (sub Y Z) X ↔ Up (difference (name Y) (name Z)) (name X) :=
  margin (PrimitiveIncrement.supply (name_exact Y).1 (name_exact Z).1) (name_exact X).1
    (PrimitiveIncrement.below (name_exact Y).2.1 (name_exact Z).2.1) (name_exact X).2.1
    (fun _ => ⟨Iff.rfl,Iff.rfl⟩) (name_exact X).2.2

private theorem lower_sum :
    less (plus X Z) Y ↔ Up (total (name X) (name Z)) (name Y) :=
  margin (PrimitiveIncrement.supply (name_exact X).1 (OrientedCut.supply (name_exact Z).1))
    (name_exact Y).1
    (PrimitiveIncrement.below (name_exact X).2.1 (OrientedCut.cauchy (name_exact Z).2.1))
    (name_exact Y).2.1 (fun _ => ⟨Iff.rfl,Iff.rfl⟩) (name_exact Y).2.2

private theorem upper_sum :
    less Y (plus X Z) ↔ Up (name Y) (total (name X) (name Z)) :=
  margin (name_exact Y).1
    (PrimitiveIncrement.supply (name_exact X).1 (OrientedCut.supply (name_exact Z).1))
    (name_exact Y).2.1
    (PrimitiveIncrement.below (name_exact X).2.1 (OrientedCut.cauchy (name_exact Z).2.1))
    (name_exact Y).2.2 (fun _ => ⟨Iff.rfl,Iff.rfl⟩)

theorem lower_translate : less X (sub Y Z) ↔ less (plus X Z) Y := by
  apply lower_sub.trans
  apply Iff.trans _ lower_sum.symm
  constructor
  · rintro ⟨k,p,i,t⟩
    refine ⟨k,p,i,?_⟩
    intro v y h g
    obtain ⟨x,z,a,b,rfl⟩ := total_late.mp h
    exact moveL.mp (t x _ a (PrimitiveIncrement.late.mpr ⟨y,z,g,b,rfl⟩))
  rintro ⟨k,p,i,t⟩
  refine ⟨k,p,i,?_⟩
  intro x v h g
  obtain ⟨y,z,a,b,rfl⟩ := PrimitiveIncrement.late.mp g
  exact moveL.mpr (t _ y (total_late.mpr ⟨x,z,h,b,rfl⟩) a)

theorem upper_translate : less (sub Y Z) X ↔ less Y (plus X Z) := by
  apply upper_sub.trans
  apply Iff.trans _ upper_sum.symm
  constructor
  · rintro ⟨k,p,i,t⟩
    refine ⟨k,p,i,?_⟩
    intro y v g h
    obtain ⟨x,z,a,b,rfl⟩ := total_late.mp h
    exact moveU.mp (t _ x (PrimitiveIncrement.late.mpr ⟨y,z,g,b,rfl⟩) a)
  rintro ⟨k,p,i,t⟩
  refine ⟨k,p,i,?_⟩
  intro v x g h
  obtain ⟨y,z,a,b,rfl⟩ := PrimitiveIncrement.late.mp g
  exact moveU.mpr (t y _ a (total_late.mpr ⟨x,z,h,b,rfl⟩))

theorem plus_comm (X Y : Point) : Same (plus X Y) (plus Y X) := by
  intro p
  constructor
  · exact ⟨fun ⟨k,v,i,t⟩ => ⟨k,v,i,fun _ w => t _ (swap w)⟩,
      fun ⟨k,v,i,t⟩ => ⟨k,v,i,fun _ w => t _ (swap w)⟩⟩
  exact ⟨fun ⟨k,v,i,t⟩ => ⟨k,v,i,fun _ w => t _ (swap w)⟩,
    fun ⟨k,v,i,t⟩ => ⟨k,v,i,fun _ w => t _ (swap w)⟩⟩

theorem swap_lower : less X (sub Y Z) ↔ less Z (sub Y X) := by
  apply lower_translate.trans
  apply Iff.trans _ lower_translate.symm
  exact ⟨fun ⟨p,u,l⟩ => ⟨p,((plus_comm X Z p).2.mp u),l⟩,
    fun ⟨p,u,l⟩ => ⟨p,((plus_comm X Z p).2.mpr u),l⟩⟩

theorem swap_upper : less (sub Y Z) X ↔ less (sub Y X) Z := by
  apply upper_translate.trans
  apply Iff.trans _ upper_translate.symm
  exact ⟨fun ⟨p,u,l⟩ => ⟨p,u,((plus_comm X Z p).1.mp l)⟩,
    fun ⟨p,u,l⟩ => ⟨p,u,((plus_comm X Z p).1.mpr l)⟩⟩

def translation (e : Ext) : Translation (host e) :=
  ⟨plus,sub,fun p q => e _ _ (rat_sub p q),lower_translate,upper_translate,swap_lower,swap_upper⟩

#print axioms plus_comm
#print axioms lower_translate
#print axioms upper_translate
#print axioms swap_lower
#print axioms swap_upper
#print axioms translation

-- The very same open-ray convergence as HostLimit.Tends, without
-- assuming literal equality of extensionally equivalent predicates.
def Converges (F : Family) (X : Point) :=
  (∀ A, less A X → ∃ n, ∀ p, Late F n p → less A (rat p)) ∧
  (∀ B, less X B → ∃ n, ∀ p, Late F n p → less (rat p) B)

theorem order_limit (h : Represents F X) : Converges F X := by
  constructor
  · rintro A ⟨p,a,b⟩
    obtain ⟨k,hk,n,f⟩ := (h p).1.mpr b
    exact ⟨n,fun q g => ⟨p,a,RelationalTail.pos hk (f _ g)⟩⟩
  rintro B ⟨p,a,b⟩
  obtain ⟨k,hk,n,f⟩ := (h p).2.mpr a
  exact ⟨n,fun q g => ⟨p,RelationalTail.pos hk (f _ g),b⟩⟩

theorem order_unique (s : Supply F) (a : Converges F X) (b : Converges F Y) : Same X Y := by
  have rule {U V : Point} (h : Converges F U) (g : Converges F V) (e : less U V) : False := by
    obtain ⟨p,t,w⟩ := dense e
    obtain ⟨i,f⟩ := h.2 _ t
    obtain ⟨j,r⟩ := g.1 _ w
    obtain ⟨z,v⟩ := s (i+j)
    exact asymm (f z (lower_cutoff (Nat.le_add_right _ _) v))
      (r z (lower_cutoff (Nat.le_add_left _ _) v))
  exact tight (rule a b) (rule b a)

theorem difference_limit (s : Supply F) (t : Supply G)
    (h : Represents F X) (g : Represents G Y) :
    Converges (difference F G) (sub X Y) := order_limit (sub_rep s t h g)

open ReverseLocal (atPoint)
open WindowAddition (window)
variable {P : Value → Family} {H : Value → Value → Prop} {a b : Value}

-- The existence of actual late window readings is established directly,
-- without inferring supply by negating an empty tail.
theorem metric (ab : CutAudit.lt a b) (denseG : DenseGauge.Dense H a b)
    (h : MetricProbe.Derivative P H a b) (s : EndpointTest.Supplied P a b)
    (bar : GaugeBar.Bar a b) :
    Supply (window H a b) ∧ ∃ X Y, Converges (atPoint P a) X ∧ Converges (atPoint P b) Y ∧
      Converges (window H a b) (sub Y X) ∧
      ∀ Z, Converges (window H a b) Z → Same Z (sub Y X) := by
  have d := PrimitiveRate.derivative (MetricProbe.derivative h) s
  have w : WindowSlope.le a b := weak ab
  have c := fun x => PositiveOrdinary.primitive (x:=x) d
  have common := PointBracket.common ab denseG (PositiveAnchor.brackets d s c) s
    (fun x y _ _ _ => BarTransfer.transfer ab bar x y)
  have g := SecantBand.strict common
  have adapted := DenseGauge.adapted w g denseG (fun _ hj n => GaugeCompact.locate w
    (GaugeBar.finite w (DenseGauge.charts ab denseG g hj n) bar))
  have sw : Supply (window H a b) := by
    intro n
    obtain ⟨z,e⟩ := GaugeWindow.supplied w adapted s n
    exact ⟨z,GaugeWindow.inclusion e⟩
  have sa := s a (refl _) w
  have sb := s b w (refl _)
  let X := value (CleanCut.cut sa (c a (refl _) w))
  let Y := value (CleanCut.cut sb (c b w (refl _)))
  have l : Represents (atPoint P a) X := fun _ => ⟨Iff.rfl,Iff.rfl⟩
  have r : Represents (atPoint P b) Y := fun _ => ⟨Iff.rfl,Iff.rfl⟩
  have rep : Represents (window H a b) (sub Y X) :=
    CutHost.reverse (MetricProbe.ordinary ab denseG h s bar) sa sb l r
  exact ⟨sw,X,Y,order_limit l,order_limit r,order_limit rep,
    fun _ z => order_unique sw z (order_limit rep)⟩

#print axioms order_limit
#print axioms order_unique
#print axioms difference_limit
#print axioms metric
end CutHost
