import GaugeOrdinary
import CleanCut
import CutMesh
import MetricProbe
set_option autoImplicit false
namespace HostLimit
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Lower Upper Sep lower_cutoff)
open SignedOrderCore PairArithmetic
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open ReverseLocal (atPoint)
open WindowAddition (window)

-- Strictly ordered target with a dense copy of our rational codes.
-- No operations on target points are needed for cut interpretation.
structure Host (A : Type) where
  lt : A → A → Prop
  rat : Value → A
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  asymm : ∀ {a b}, lt a b → ¬lt b a
  tight : ∀ {a b}, ¬lt a b → ¬lt b a → a=b
  cotrans : ∀ {a b}, lt a b → ∀ c, lt a c ∨ lt c b
  dense : ∀ {a b}, lt a b → ∃ p, lt a (rat p) ∧ lt (rat p) b
  embed : ∀ {p q}, lt (rat p) (rat q) ↔ CutAudit.lt p q

variable {A : Type} {D : Host A} {F G : Family} {x y z : A}

-- Ordinary order convergence against arbitrary host points, not only
-- rational thresholds. A cutoff may depend on the open ray.
def Tends (D : Host A) (F : Family) (x : A) :=
  (∀ a, D.lt a x → ∃ n, ∀ r, Late F n r → D.lt a (D.rat r)) ∧
  (∀ b, D.lt x b → ∃ n, ∀ r, Late F n r → D.lt (D.rat r) b)

def Reads (D : Host A) (F : Family) (x : A) :=
  ∀ p, (Lower F p ↔ D.lt (D.rat p) x) ∧ (Upper F p ↔ D.lt x (D.rat p))

-- Supremum principle only for inhabited bounded rational subsets.
-- The strict characterization states that elements approach from below.
def Complete (D : Host A) :=
  ∀ S : Value → Prop, (∃ p, S p) → (∃ b, ∀ p, S p → D.lt (D.rat p) b) →
    ∃ x, ∀ y, D.lt y x ↔ ∃ p, S p ∧ D.lt y (D.rat p)

theorem realize (sup : Complete D) (c : CutShape.IsCut F) :
    ∃ x, Reads D F x := by
  obtain ⟨q,w⟩ := c.inhabited_upper
  obtain ⟨x,h⟩ := sup (Lower F) c.inhabited_lower
    ⟨D.rat q,fun _ i => D.embed.mpr (c.separated _ _ i w)⟩
  have low (p : Value) : Lower F p ↔ D.lt (D.rat p) x := by
    constructor
    · intro l
      obtain ⟨r,t,i⟩ := c.rounded_lower p l
      exact (h _).mpr ⟨r,i,D.embed.mpr t⟩
    intro e
    obtain ⟨r,i,t⟩ := (h _).mp e
    exact c.closed_lower p r (weak (D.embed.mp t)) i
  refine ⟨x,fun p => ⟨low p,?_⟩⟩
  constructor
  · intro u
    obtain ⟨r,t,i⟩ := c.rounded_upper p u
    apply (D.cotrans (D.embed.mpr t) x).resolve_left
    intro bad
    exact noLt (refl _) (c.separated _ _ ((low r).mpr bad) i)
  intro u
  obtain ⟨r,t,i⟩ := D.dense u
  exact (c.located r p (D.embed.mp i)).resolve_left (fun l => D.asymm t ((low r).mp l))

theorem tends (h : Reads D F x) : Tends D F x := by
  constructor
  · intro a e
    obtain ⟨p,l,r⟩ := D.dense e
    obtain ⟨k,hk,n,t⟩ := (h p).1.mpr r
    exact ⟨n,fun z g => D.trans l (D.embed.mpr (RelationalTail.pos hk (t z g)))⟩
  intro b e
  obtain ⟨p,l,r⟩ := D.dense e
  obtain ⟨k,hk,n,t⟩ := (h p).2.mpr l
  exact ⟨n,fun z g => D.trans (D.embed.mpr (RelationalTail.pos hk (t z g))) r⟩

private theorem start {p q : Value} (h : CutAudit.lt p q) : Sep (p.d*q.d) p q := by
  have w := scale (mulPos p.pos q.pos) (show 1≤q.v*p.d-p.v*q.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

theorem probes (h : Tends D F x) (p : Value) :
    (D.lt (D.rat p) x → Lower F p) ∧ (D.lt x (D.rat p) → Upper F p) := by
  constructor
  · intro e
    obtain ⟨q,l,r⟩ := D.dense e
    obtain ⟨n,t⟩ := h.1 _ r
    have k := mulPos p.pos q.pos
    exact ⟨_,k,n,fun z g => CutMesh.right k (weak (D.embed.mp (t z g))) (start (D.embed.mp l))⟩
  intro e
  obtain ⟨q,l,r⟩ := D.dense e
  obtain ⟨n,t⟩ := h.2 _ l
  have k := mulPos q.pos p.pos
  exact ⟨_,k,n,fun z g => CutMesh.left k (weak (D.embed.mp (t z g))) (start (D.embed.mp r))⟩

theorem reads (h : Tends D F x) (c : CutShape.IsCut F) : Reads D F x := by
  intro p
  refine ⟨⟨?_,(probes h p).1⟩,⟨?_,(probes h p).2⟩⟩
  · intro l
    obtain ⟨q,t,i⟩ := c.rounded_lower p l
    apply (D.cotrans (D.embed.mpr t) x).resolve_right
    intro bad
    exact noLt (refl _) (c.separated _ _ i ((probes h q).2 bad))
  intro u
  obtain ⟨q,t,i⟩ := c.rounded_upper p u
  apply (D.cotrans (D.embed.mpr t) x).resolve_left
  intro bad
  exact noLt (refl _) (c.separated _ _ ((probes h q).1 bad) i)

theorem unique (s : Supply F) (h : Tends D F x) (g : Tends D F y) : x=y := by
  have rule {a b : A} (f : Tends D F a) (j : Tends D F b) (ab : D.lt a b) : False := by
    obtain ⟨p,l,r⟩ := D.dense ab
    exact RelationalTail.disjoint s ((probes j p).1 r) ((probes f p).2 l)
  exact D.tight (rule h g) (rule g h)

-- Only these translation laws for differences are used. Any ordered
-- additive group with the indicated rational embedding supplies them.
structure Translation (D : Host A) where
  plus : A → A → A
  sub : A → A → A
  ratSub : ∀ p q, D.rat (add p (neg q)) = sub (D.rat p) (D.rat q)
  lower : ∀ {l y x}, D.lt l (sub y x) ↔ D.lt (plus l x) y
  upper : ∀ {u y x}, D.lt (sub y x) u ↔ D.lt y (plus u x)
  swapL : ∀ {l y x}, D.lt l (sub y x) ↔ D.lt x (sub y l)
  swapU : ∀ {u y x}, D.lt (sub y x) u ↔ D.lt (sub y u) x

theorem subtract (T : Translation D) (l : Tends D F x) (r : Tends D G y) :
    Tends D (difference G F) (T.sub y x) := by
  constructor
  · intro a e
    obtain ⟨p,i,j⟩ := D.dense (T.swapL.mp e)
    obtain ⟨n,f⟩ := l.2 _ i
    obtain ⟨m,g⟩ := r.1 _ (T.lower.mp (T.swapL.mpr j))
    refine ⟨n+m,?_⟩
    intro z h
    obtain ⟨v,u,hv,hu,rfl⟩ := PrimitiveIncrement.late.mp h
    rw [T.ratSub]
    exact T.swapL.mpr (D.trans (f _ (lower_cutoff (Nat.le_add_right _ _) hu))
      (T.swapL.mp (T.lower.mpr (g _ (lower_cutoff (Nat.le_add_left _ _) hv)))))
  intro a e
  obtain ⟨p,i,j⟩ := D.dense (T.swapU.mp e)
  obtain ⟨n,f⟩ := l.1 _ j
  obtain ⟨m,g⟩ := r.2 _ (T.upper.mp (T.swapU.mpr i))
  refine ⟨n+m,?_⟩
  intro z h
  obtain ⟨v,u,hv,hu,rfl⟩ := PrimitiveIncrement.late.mp h
  rw [T.ratSub]
  exact T.swapU.mpr (D.trans (T.swapU.mp (T.upper.mpr (g _ (lower_cutoff (Nat.le_add_left _ _) hv))))
    (f _ (lower_cutoff (Nat.le_add_right _ _) hu)))

variable {P : Value → Family} {H : Value → Value → Prop} {a b : Value}

-- If endpoint representatives are already known, no host completeness
-- is needed. All late ordinary rational readings converge to the actual
-- difference in the host, not only to a cut with the same name.
theorem reverse (T : Translation D) (h : GaugeOrdinary.Conclusion P H a b)
    (l : Tends D (atPoint P a) x) (r : Tends D (atPoint P b) y) :
    Tends D (window H a b) (T.sub y x) := by
  have inc := subtract T l r
  constructor
  · intro v e
    obtain ⟨p,i,j⟩ := D.dense e
    obtain ⟨k,hk,n,t⟩ := (h.2.2 p).1.mpr ((probes inc p).1 j)
    exact ⟨n,fun z g => D.trans i (D.embed.mpr (RelationalTail.pos hk (t z g)))⟩
  intro v e
  obtain ⟨p,i,j⟩ := D.dense e
  obtain ⟨k,hk,n,t⟩ := (h.2.2 p).2.mpr ((probes inc p).2 i)
  exact ⟨n,fun z g => D.trans (D.embed.mpr (RelationalTail.pos hk (t z g))) j⟩

theorem realize_reverse (T : Translation D) (sup : Complete D)
    (h : GaugeOrdinary.Conclusion P H a b)
    (sa : Supply (atPoint P a)) (sb : Supply (atPoint P b))
    (ca : Cauchy (atPoint P a)) (cb : Cauchy (atPoint P b)) :
    ∃ x y, Tends D (atPoint P a) x ∧ Tends D (atPoint P b) y ∧
      Tends D (window H a b) (T.sub y x) ∧
      ∀ z, Tends D (window H a b) z → z = T.sub y x := by
  obtain ⟨x,l⟩ := realize sup (CleanCut.cut sa ca)
  obtain ⟨y,r⟩ := realize sup (CleanCut.cut sb cb)
  have e := reverse T h (tends l) (tends r)
  refine ⟨x,y,tends l,tends r,e,?_⟩
  intro z g
  have a' := reads e h.2.1
  have b' := reads g h.2.1
  apply D.tight
  · intro bad
    obtain ⟨p,i,j⟩ := D.dense bad
    exact D.asymm i ((b' p).1.mp ((a' p).1.mpr j))
  intro bad
  obtain ⟨p,i,j⟩ := D.dense bad
  exact D.asymm i ((a' p).1.mp ((b' p).1.mpr j))

-- Concrete instances of the previous conditional theorem on the project
-- derivative API, including positive evidence of arbitrarily fine grids.
theorem metric (T : Translation D) (sup : Complete D)
    (ab : CutAudit.lt a b) (dense : DenseGauge.Dense H a b)
    (h : MetricProbe.Derivative P H a b) (s : EndpointTest.Supplied P a b)
    (bar : GaugeBar.Bar a b) :
    Supply (window H a b) ∧ ∃ x y, Tends D (atPoint P a) x ∧ Tends D (atPoint P b) y ∧
      Tends D (window H a b) (T.sub y x) ∧
      ∀ z, Tends D (window H a b) z → z = T.sub y x := by
  have r := PrimitiveRate.derivative (MetricProbe.derivative h) s
  have w : WindowSlope.le a b := weak ab
  have c := fun x => PositiveOrdinary.primitive (x:=x) r
  have ca := c a (refl _) w
  have cb := c b w (refl _)
  refine ⟨?_,realize_reverse T sup (MetricProbe.ordinary ab dense h s bar)
    (s _ (refl _) w) (s _ w (refl _)) ca cb⟩
  have common := PointBracket.common ab dense (PositiveAnchor.brackets r s c) s
    (fun x y _ _ _ => BarTransfer.transfer ab bar x y)
  have g := SecantBand.strict common
  have adapted := DenseGauge.adapted w g dense (fun _ hj n => GaugeCompact.locate w
    (GaugeBar.finite w (DenseGauge.charts ab dense g hj n) bar))
  intro n
  obtain ⟨z,e⟩ := GaugeWindow.supplied w adapted s n
  exact ⟨z,GaugeWindow.inclusion e⟩

#print axioms metric
#print axioms realize
#print axioms tends
#print axioms probes
#print axioms reads
#print axioms unique
#print axioms subtract
#print axioms reverse
#print axioms realize_reverse
end HostLimit
