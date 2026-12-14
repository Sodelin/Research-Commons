import IntrinsicRealFTC
import BarTransfer
set_option autoImplicit false
namespace IntrinsicCharts
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Sep Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open AdjacentSplice (Same delta)
open EndpointMotion (add)
open CutAudit (lt Core)
open CutHost (rat name name_exact)
open GaugeLedger (linear telescope unit)
open IntrinsicGauge (Assignment Gauge Cover Sum)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open IntrinsicReal (Frame)
open IntrinsicSlope (Continuous)
variable {a b x y z l u i o p q : Value} {j k : Int} {D : Assignment}

-- Rational order calculations from GaugeLedger.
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




-- The split is on the rational interval alone, never the location
-- of a completed tag relative to a seam. No new tag is selected.
abbrev Bound := Value → Value → Prop

inductive Trace (B : Bound) : Value → Value → Value → Prop where
  | leaf {x y f} : le x y → (∀ t, le x t → le t y → B t f) → Trace B x y (area x y f)
  | join {x y z f g} : Trace B x y f → Trace B y z g → Trace B x z (add f g)

variable {B C : Bound}
theorem ordered (s : Trace B x y u) : le x y := by
  induction s with
  | leaf h _ => exact h
  | join _ _ e f => exact trans e f

theorem split (s : Trace B x z u) (xy : le x y) (yz : le y z) :
    ∃ i o, Trace B x y i ∧ Trace B y z o ∧ le (add i o) u := by
  induction s with
  | leaf _ w =>
    exact ⟨_,_,.leaf xy (fun t a' b' => w t a' (trans b' yz)),
      .leaf yz (fun t a' b' => w t (trans xy a') b'),asle (telescope _ _ _ _)⟩
  | @join x m z f g a' b' left right =>
    by_cases e : y.v*m.d<m.v*y.d
    · obtain ⟨i,o,h,j,c⟩ := left xy (weak e)
      refine ⟨_,_,h,.join j b',?_⟩
      rw [←assoc]
      exact both c (refl _)
    obtain ⟨i,o,h,j,c⟩ := right (order e) yz
    refine ⟨_,_,.join a' h,j,?_⟩
    rw [assoc]
    exact monotone _ c

theorem compare (cross : ∀ x l u, B x l → C x u → le l u)
    (s : Trace B x y l) (t : Trace C x y u) : le l u := by
  induction s generalizing u with
  | @leaf x y f xy w =>
    clear xy
    induction t with
    | leaf e g => exact scaleLe e (cross _ _ _ (w _ (refl _) e) (g _ (refl _) e))
    | @join x m y a' b' r s left right =>
      exact trans (asle (show Same _ _ from (telescope x m y f).symm))
        (both (left (fun z p q => w z p (trans q (ordered s))))
              (right (fun z p q => w z (trans (ordered r) p) q)))
  | join r s left right =>
    obtain ⟨_,_,i,o,c⟩ := split t (ordered r) (ordered s)
    exact trans (both (left i) (right o)) c

#print axioms split
#print axioms compare

-- An arbitrarily thin ordinate enclosure certified throughout each
-- chart at rational arguments alone. Chart radii can vary freely.
def box (D : Assignment) (L U : Value → Prop) (l u : Value) :=
  ∃ Y, D L U Y ∧ Supply Y ∧ Cauchy Y ∧ Lower Y l ∧ Upper Y u

def chart (D : Assignment) (a b : Value) (j : Int) : Gauge :=
  fun L U p q l u => L p ∧ U q ∧ box D L U l u ∧ ¬Sep j l u ∧
    ∀ x, le a x → le x b → lt p x → lt x q → box D (rat x).L (rat x).U l u

def Charts (D : Assignment) (a b : Value) :=
  ∀ j : Int, 0<j → Cover D a b (chart D a b j)

def Pointwise (D : Assignment) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ x, lt b x → U x) →
    ∃ X Y, (∀ x, (Lower X x ↔ L x) ∧ (Upper X x ↔ U x)) ∧
      Supply Y ∧ Cauchy Y ∧ Continuous D a b X Y

theorem charts (h : Pointwise D a b) : Charts D a b := by
  intro j hj
  refine ⟨?_,fun _ _ _ _ _ _ g => ⟨g.1,g.2.1,g.2.2.1⟩⟩
  intro L U c lo hi
  obtain ⟨X,Y,e,sy,cy,con⟩ := h L U c lo hi
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := CleanCut.inhabited sy cy
  obtain ⟨l,u,yl,yu,small⟩ := CutMesh.narrow (MetricChart.core sy cy) hv hw hj
  obtain ⟨p,q,i,o,f⟩ := con l u yl yu
  have lp := (e p).1.mp i
  have uq := (e q).2.mp o
  have d := f L U c lo hi lp uq
  refine ⟨p,q,l,u,⟨lp,uq,d,small,?_⟩,lp,uq,d⟩
  intro x ax xb px xq
  exact f _ _ (rat x).core (fun _ z => tt z ax) (fun _ z => tl xb z) px xq

def lo (D : Assignment) (a b : Value) : Bound :=
  fun x l => le a x ∧ le x b ∧ ∃ u, box D (rat x).L (rat x).U l u

def hi (D : Assignment) : Bound :=
  fun x u => ∃ l, box D (rat x).L (rat x).U l u

theorem trace (hj : 0<j) (s : Sum (chart D a b j) a b k x y l u) :
    Trace (lo D a b) x y l ∧ Trace (hi D) x y u ∧ le u (add l (area x y (unit hj))) := by
  induction s with
  | @leaf x y L U p q l u ax xy yb _ _ _ _ w px yq _ _ =>
    obtain ⟨_,_,_,g,f⟩ := w
    exact ⟨.leaf xy (fun t r s => ⟨trans ax r,trans s yb,u,
      f t (trans ax r) (trans s yb) (tt px r) (tl s yq)⟩),
      .leaf xy (fun t r s => ⟨l,f t (trans ax r) (trans s yb) (tt px r) (tl s yq)⟩),
      trans (scaleLe xy (error hj g)) (asle (linear _ _ _ _))⟩
  | join _ _ f g =>
    refine ⟨.join f.1 g.1,.join f.2.1 g.2.1,trans (both f.2.2 g.2.2) ?_⟩
    rw [exchange]
    exact monotone _ (asle (telescope _ _ _ _))

theorem overlap (o' : Ordered D D a b) (x l u : Value)
    (s : lo D a b x l) (t : hi D x u) : le l u := by
  obtain ⟨ax,xb,_,Y,dy,sy,cy,yl,_⟩ := s
  obtain ⟨_,Z,dz,sz,cz,_,zu⟩ := t
  have yz := o' _ _ (rat x).core (fun _ z => tt z ax) (fun _ z => tl xb z)
    Y Z dy dz sy sz cy cz
  exact weak (CleanCut.separated sz (RelationalTail.lower_transfer sy yz yl) zu)

theorem cauchy (ab : le a b) (o' : Ordered D D a b) (h : Charts D a b) :
    GaugeCauchy.Cauchy D a b := by
  intro t ht
  let q := (2*t)*delta b a
  have j : 0<q+1 := by
    have e := orderJoin ab (refl (-(a.v*b.d)))
    rw [inverse] at e
    have w := scale (mulPos (positive 1) ht) e
    rw [Int.mul_zero] at w
    exact weakStrict w (show q<q+1 from refl _)
  have p : q<(q+1)*(b.d*a.d) := by
    have r := scale j (show 1≤b.d*a.d from mulPos b.pos a.pos)
    rw [timesComm _ 1,Int.one_mul] at r
    exact r
  refine ⟨_,1,positive 0,h _ j,?_⟩
  intro l u v w s d bad
  obtain ⟨_,f,e⟩ := trace j s
  obtain ⟨g,_,i⟩ := trace j d
  have vu := compare (overlap o') g f
  rcases RelationalTail.split bad u with m|n
  · exact GaugeLedger.small (mulPos (positive 1) ht) j (by exact p) e m
  exact GaugeLedger.small (mulPos (positive 1) ht) j (by exact p) i
    (CutMesh.left (mulPos (positive 1) ht) vu n)

#print axioms charts
#print axioms trace
#print axioms overlap
#print axioms cauchy

theorem restrict (ax : le a x) (yb : le y b) (h : Charts D a b) : Charts D x y := by
  intro j hj
  refine ⟨?_,fun _ _ _ _ _ _ g => ⟨g.1,g.2.1,g.2.2.1⟩⟩
  intro L U c left right
  obtain ⟨p,q,l,u,⟨lp,uq,f,narrow,e⟩,r⟩ :=
    (IntrinsicSeam.restrict ax yb (h j hj)).1 L U c left right
  exact ⟨p,q,l,u,⟨lp,uq,f,narrow,fun z i o => e z (trans ax i) (trans o yb)⟩,r⟩

theorem integrable (ab : le a b) (bar : Bar a b) (o' : Ordered D D a b) (h : Charts D a b) :
    GaugeCauchy.Integrable D a b :=
  GaugeCauchy.cut ab bar o' (cauchy ab o' h)

-- One nondegenerate bar and one global coherence condition suffice.
theorem frame (ab : lt a b) (bar : Bar a b) (o' : Ordered D D a b) (h : Charts D a b) :
    Frame D a b := by
  intro x y ax xy yb
  have b' := BarTransfer.transfer ab bar x y
  have i : Ordered D D x y :=
    fun L U c f g => o' L U c (fun _ t => f _ (tt t ax)) (fun _ t => g _ (tl yb t))
  exact ⟨b',i,integrable xy b' i (restrict ax yb h)⟩

theorem continuous_frame (ab : lt a b) (bar : Bar a b) (o' : Ordered D D a b)
    (h : Pointwise D a b) : Frame D a b := frame ab bar o' (charts h)

#print axioms restrict
#print axioms integrable
#print axioms frame
#print axioms continuous_frame
end IntrinsicCharts
