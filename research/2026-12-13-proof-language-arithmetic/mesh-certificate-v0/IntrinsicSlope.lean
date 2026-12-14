import GaugeCauchy
import IntrinsicSeam
set_option autoImplicit false
namespace IntrinsicSlope
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Lower Upper)
open WindowSlope (le area)
open AdjacentSplice (delta Same)
open EndpointMotion (add)
open CutAudit (lt Core)
open IntrinsicGauge (Assignment Gauge Cover Sum Low High)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open IntrinsicSeam (point)
open GaugeCauchy (Integrable)
open CutHost (name name_exact total)
open PrimitiveIncrement (difference)
variable {a b c x y z l u p q r s : Value} {D : Assignment} {A : Gauge} {k : Int}
variable {X Y : Family}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]


private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)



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




private theorem tl (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g




private theorem weakSame (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e]
  exact refl _

private theorem strict (ab : lt a b) (lu : lt l u) : lt (area a b l) (area a b u) := by
  have v : 0<delta b a := (gap _ _).mp ab
  have f := ltScale (mulPos b.pos a.pos) (ltScale v lu)
  dsimp only [lt,area]
  simp only [slide,timesComm,switch] at f ⊢
  exact f

-- Single-point continuity in the topology of strict rational tests,
-- relative to the fixed rational domain [a,b]. Values are whole names.
def Continuous (D : Assignment) (a b : Value) (X Y : Family) :=
  ∀ l u, Lower Y l → Upper Y u → ∃ p q, Lower X p ∧ Upper X q ∧
    ∀ L U, Core L U → (∀ t, lt t a → L t) → (∀ t, lt b t → U t) → L p → U q →
      ∃ Z, D L U Z ∧ Supply Z ∧ Cauchy Z ∧ Lower Z l ∧ Upper Z u

def strip (D : Assignment) (l u : Value) : Gauge :=
  fun L U p q v w => L p ∧ U q ∧ v=l ∧ w=u ∧
    ∃ Z, D L U Z ∧ Supply Z ∧ Cauchy Z ∧ Lower Z l ∧ Upper Z u

-- The leaf inequalities telescope for unrelated rational seam stocks.
theorem band (d : Sum (strip D l u) a b k x y r s) :
    le (area x y l) r ∧ le s (area x y u) := by
  induction d with
  | leaf _ _ _ _ _ _ _ w _ _ _ _ =>
    obtain ⟨_,_,rfl,rfl,_⟩ := w
    exact ⟨refl _,refl _⟩
  | @join x y z _ _ _ _ _ _ f g =>
    exact ⟨trans (weakSame (show Same _ _ from (GaugeLedger.telescope x y z l).symm))
        (both f.1 g.1),
      trans (both f.2 g.2) (weakSame (GaugeLedger.telescope x y z u))⟩

-- A strict local band for all nearby subintervals, even ones that
-- do not straddle X. No bar, primitive or integrability used here.
theorem local_band (h : Continuous D a b X Y) (sy : Supply Y) (cy : Cauchy Y)
    (lo : Lower Y l) (hi : Upper Y u) :
    ∃ p q, Lower X p ∧ Upper X q ∧
      ∀ x y, le a x → le y b → lt p x → lt x y → lt y q →
        Low D x y (area x y l) ∧ High D x y (area x y u) := by
  have c := CleanCut.cut sy cy
  obtain ⟨v,lv,i⟩ := c.rounded_lower l lo
  obtain ⟨w,wu,j⟩ := c.rounded_upper u hi
  obtain ⟨p,q,lp,uq,f⟩ := h v w i j
  refine ⟨p,q,lp,uq,?_⟩
  intro x y ax yb px xy yq
  have cover : Cover D x y (strip D v w) := by
    constructor
    · intro L U e left right
      have z := f L U e (fun t g => left t (tt g ax))
        (fun t g => right t (tl yb g)) (left p px) (right q yq)
      exact ⟨p,q,v,w,⟨left p px,right q yq,rfl,rfl,z⟩,left p px,right q yq,z⟩
    rintro L U p' q' r s ⟨g,t,rfl,rfl,z⟩
    exact ⟨g,t,z⟩
  exact ⟨⟨_,strict xy lv,_,_,positive 0,cover,fun _ _ d => (band d).1⟩,
    ⟨_,strict xy wu,_,_,positive 0,cover,fun _ _ d => (band d).2⟩⟩

#print axioms band
#print axioms local_band

-- Canonical accumulation names. No choice of an approaching sequence.
def value (g : Integrable D a b) : Family := name (point g)

theorem increment (ab : le a b) (bc : le b c) (i : Bar a b) (j : Bar b c)
    (e : Ordered D D a b) (f : Ordered D D b c)
    (s : Integrable D a b) (t : Integrable D b c) (w : Integrable D a c)
    (p : Value) :
    (Lower (difference (value w) (value s)) p ↔ Low D b c p) ∧
    (Upper (difference (value w) (value s)) p ↔ High D b c p) := by
  obtain ⟨sx,cx,ex⟩ := name_exact (point s)
  obtain ⟨sy,cy,ey⟩ := name_exact (point t)
  obtain ⟨sz,cz,ez⟩ := name_exact (point w)
  have h : MovingSeam.Exact (value s) (value t) (total (value s) (value t)) := by
    intro n
    obtain ⟨x,u⟩ := sx n
    obtain ⟨y,v⟩ := sy n
    exact ⟨x,y,u,v,CutHost.total_late.mpr ⟨x,y,u,v,rfl⟩⟩
  have ct : Cauchy (total (value s) (value t)) :=
    PrimitiveIncrement.below cx (OrientedCut.cauchy cy)
  obtain ⟨_,_,st,cut⟩ := PureSeam.exact_cuts h cx cy ct
  have eq := (IntrinsicSeam.criterion ab bc i j e f s t).mp w.1.locate
  have same : NamedGraph.Agree (value w) (total (value s) (value t)) := by
    apply (RelationalTail.same_iff sz st cz ct).mpr
    intro z
    apply ((ez z).1.trans (eq z).1).trans
    apply Iff.trans _ (cut z).1.symm
    constructor
    · rintro ⟨m,n,g,d,r⟩
      exact ⟨m,n,(ex m).1.mpr g,(ey n).1.mpr d,r⟩
    rintro ⟨m,n,g,d,r⟩
    exact ⟨m,n,(ex m).1.mp g,(ey n).1.mp d,r⟩
  obtain ⟨sd,_,back⟩ := PrimitiveIncrement.exact_increment h cx cy ct
  have out := NamedGraph.trans sd (PrimitiveIncrement.congr same ⟨cx,cx⟩) back
  have read := FixedSorted.both (PrimitiveIncrement.supply sz sx) sy out p
  exact ⟨(read.1.trans (ey p).1),(read.2.trans (ey p).2)⟩

-- All secants of the actual base-a accumulation, in strict
-- quotient-free form. Both endpoints may move independently.
theorem forward (h : Continuous D a b X Y) (sy : Supply Y) (cy : Cauchy Y)
    (lo : Lower Y l) (hi : Upper Y u) :
    ∃ p q, Lower X p ∧ Upper X q ∧
      ∀ x y, le a x → le y b → lt p x → lt x y → lt y q →
      Bar a x → Bar x y → Ordered D D a x → Ordered D D x y →
      ∀ i : Integrable D a x, Integrable D x y → ∀ j : Integrable D a y,
        Lower (difference (value j) (value i)) (area x y l) ∧
        Upper (difference (value j) (value i)) (area x y u) := by
  obtain ⟨p,q,lp,uq,g⟩ := local_band h sy cy lo hi
  refine ⟨p,q,lp,uq,?_⟩
  intro x y ax yb px xy yq m n e f i t j
  have move := increment ax (weak xy) m n e f i t j
  obtain ⟨low,high⟩ := g x y ax yb px xy yq
  exact ⟨(move _).1.mpr low,(move _).2.mpr high⟩

#print axioms increment
#print axioms forward
end IntrinsicSlope
