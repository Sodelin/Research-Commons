import WindowFTC
set_option autoImplicit false
namespace CofinalFTC
open RealGrid (Partition complete realize)
open ClosureTag (Adheres Estimate)
open CutHost (Point rat less)
open PiecewiseMesh (pair assemble)
open RateGate (Ready)
open RelationalTail (Sep lower_cutoff)
open WidthCancel (scaled)
open FreeSeam OrdinaryTag
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

variable {X Y Z T V : Point} {S U : Family} {G : Graph} {v w : Value} {n : Nat}



open RealWindow (Span readings)
open RealGrid (guess)
open RationalDensity (Band values)
open WindowRate (rate secant)
open CutShape (IsCut)
open ClosureTag (Inside)
open MetricChart (Close)
open RelationalTail (mid)
open SignedOrderCore PairArithmetic


open WindowFTC (Law ThinAt Limit)
variable {H : Graph}
private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d



-- No continuous extension is required. One witness, not all, must
-- be obtainable arbitrarily late for each fixed small positive window.
def Hits (S : Family) (l u : Value) :=
  ∀ n, ∃ z, Late S n z ∧ le l z ∧ le z u

def Test (G : Graph) (a c : Value) (T V : Point) :=
  ∀ l u, V.L l → V.U u → ∃ m : Int, 0<m ∧
    ∀ X Y, Span a c X Y → Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      Hits (rate G a c X Y) l u

theorem bracket (e : Cauchy S) (b : Hits S l u) (il : lt x l) (uj : lt u y) :
    Lower S x ∧ Upper S y := by
  have hk := mulPos x.pos l.pos
  have hj := mulPos u.pos y.pos
  have t := mulPos (positive 1) hk
  have g := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := e _ t
  obtain ⟨j,h⟩ := e _ g
  obtain ⟨v,v',lv,_⟩ := b i
  obtain ⟨w,w',_,wu⟩ := b j
  exact ⟨⟨_,t,i,fun z hz => (RelationalTail.split
    (CutMesh.right hk lv (gapSep il)) z).resolve_right (f v z v' hz)⟩,
    ⟨_,g,j,fun z hz => (RelationalTail.split
      (CutMesh.left hj wu (gapSep uj)) z).resolve_left (h z w hz w')⟩⟩

theorem criterion (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c)) :
    Limit G a c T V ↔ Test G a c T V := by
  constructor
  · intro f l u vl vu
    obtain ⟨k,hk,p⟩ := MetricChart.slack (RealGrid.supply V) (RealGrid.lower vl) (RealGrid.upper vu)
    obtain ⟨m,hm,t⟩ := f k hk
    refine ⟨m,hm,?_⟩
    intro X Y d x y n
    obtain ⟨⟨i,hi,r,b⟩,⟨j,hj,w,g⟩⟩ := p _ (t X Y d x y).1
    obtain ⟨v,e⟩ := (WindowRate.ready (WindowRate.restriction s h d)).1 (n+(r+w))
    have e' := lower_cutoff (Nat.le_add_left _ _) e
    exact ⟨v,lower_cutoff (Nat.le_add_right _ _) e,
      weak (RelationalTail.pos hi (b _ (lower_cutoff (Nat.le_add_right _ _) e'))),
      weak (RelationalTail.pos hj (g _ (lower_cutoff (Nat.le_add_left _ _) e')))⟩
  intro f k hk
  obtain ⟨l,u,vl,vu,b⟩ := MetricProbe.tight (RealGrid.supply V) (RealGrid.ready V).2 hk
  obtain ⟨l',ll',vl'⟩ := V.core.left _ ((RealGrid.tests V l).1.mp vl)
  obtain ⟨u',u'u,vu'⟩ := V.core.right _ ((RealGrid.tests V u).2.mp vu)
  obtain ⟨m,hm,e⟩ := f _ _ vl' vu'
  refine ⟨m,hm,?_⟩
  intro X Y d x y
  obtain ⟨i,j⟩ := bracket (WindowRate.ready (WindowRate.restriction s h d)).2
    (e X Y d x y) ll' u'u
  exact ⟨b _ i j,fun Z z => b _ ((WindowRate.transport s h d z l).1.mp i)
    ((WindowRate.transport s h d z u).2.mp j)⟩

def Included (H G : Graph) (a c : Value) :=
  ∀ T V, Adheres H a c T V → Adheres G a c T V

theorem subset (e : ∀ x v, le a x → le x c → H x v → G x v) : Included H G a c := by
  intro T V h p q l u tp tq vl vu
  obtain ⟨x,v,ax,xc,g,b⟩ := h _ _ _ _ tp tq vl vu
  exact ⟨x,v,ax,xc,e x v ax xc g,b⟩

theorem lift (e : Included H G a c) (t : Partition H a c k X Y S) :
    Partition G a c k X Y S := by
  induction t with
  | leaf h g q w => exact .leaf h g q (e _ _ w)
  | join _ _ x y => exact .join x y

theorem read (e : Included H G a c) (t : Late (readings H a c X Y) n v) :
    Late (readings G a c X Y) n v := by
  obtain ⟨i,p,S,h,b⟩ := t
  exact ⟨i,p,S,lift e h,b⟩

theorem transfer (e : Included H G a c) (t : Late (rate H a c X Y) n v) :
    Late (rate G a c X Y) n v := by
  obtain ⟨x,f,y,g,h,i,j,q,o,s⟩ := PrimitiveRate.late.mp t
  exact PrimitiveRate.late.mpr ⟨x,f,y,g,h,i,j,read e q,o,s⟩

-- Even the witnessing subgraph can change with the requested bracket.
theorem sufficient (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c))
    (f : ∀ l u, V.L l → V.U u →
      ∃ H, Dense H a c ∧ Included H G a c ∧ Band H a c T.L T.U l u) :
    Limit G a c T V := by
  apply (criterion s h).mpr
  intro l u vl vu
  obtain ⟨H,d,e,p,q,tp,tq,b⟩ := f _ _ vl vu
  obtain ⟨m,hm,t⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tq)
  refine ⟨m,hm,?_⟩
  intro X Y g x y n
  obtain ⟨v,hv,z⟩ := WindowRate.often (RealWindow.supply d g) b
    ((RealGrid.tests X p).1.mp (t _ x).1) ((RealGrid.tests Y q).2.mp (t _ y).2) n
  exact ⟨v,transfer e hv,z⟩

#print axioms bracket
#print axioms criterion
#print axioms subset
#print axioms lift
#print axioms read
#print axioms transfer
#print axioms sufficient
end CofinalFTC
