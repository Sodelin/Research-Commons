import RealJoin
import PrimitiveCut
import MetricProbe
set_option autoImplicit false
namespace WindowRate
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

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem cofinal (k : Int) : ∃ n, k≤stage n := by
  by_cases h : 0<k
  · obtain ⟨n,e⟩ := oneRep h
    exact ⟨n,e.symm ▸ refl _⟩
  exact ⟨0,tri (order h) (weak (positive 0))⟩



variable {X Y Z T V : Point} {S U : Family} {G : Graph} {v w : Value} {n : Nat}


private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d


open RealWindow (Span readings)
open RealGrid (guess)
open PrimitiveRate (formed)
open NamedGraph (constant)
open AdjacentSplice (Same)
open JoinAudit (zero)
open RawRatio (rising)
open OrientedCut (neg)
open CutShape (IsCut)
variable {F W : Family}

private theorem fixed (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

private theorem stable (x : Value) : Cauchy (constant x) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,i⟩ ⟨_,_,j⟩ bad
  change y=x at i
  change z=x at j
  rw [i,j] at bad
  exact noLt (refl _) (RelationalTail.pos hk bad)

private theorem zeroAdd (x : Value) : add x (neg zero) = x := by
  cases x with
  | mk n d h =>
    dsimp only [add,AdjacentSplice.plus,OrientedCut.neg,zero]
    congr 1
    · rw [Int.neg_zero,zeroTimes,Int.add_zero,timesComm,Int.one_mul]
    rw [timesComm,Int.one_mul]

theorem wide (h : less X Y) : AnchoredMean.Up (guess X) (guess Y) := by
  obtain ⟨p,t,u⟩ := h
  exact NamedPositiveWidth.cutoff (RealGrid.upper t) (RealGrid.lower u)

theorem formed_ready (f : Ready F) (w : Ready W) (h : less X Y) :
    Ready (formed (guess X) F (guess Y) W) :=
  ⟨PrimitiveRate.supply (RealGrid.supply X) f.1 (RealGrid.supply Y) w.1 (wide h),
    PrimitiveCut.cauchy f.1 w.1 (RealGrid.ready X).2 (RealGrid.ready Y).2 f.2 w.2 (wide h)⟩

-- Independent approximations to the numerator and both endpoints.
def rate (G : Graph) (a c : Value) (X Y : Point) : Family :=
  formed (guess X) (constant zero) (guess Y) (readings G a c X Y)

theorem ready (e : Ready (readings G a c X Y)) : Ready (rate G a c X Y) := by
  obtain ⟨_,_,_,_,p,_⟩ := e.1 0
  exact formed_ready ⟨fixed zero,stable zero⟩ e (GridReadout.ordered p)

theorem cut (e : Ready (readings G a c X Y)) : IsCut (rate G a c X Y) :=
  CleanCut.cut (ready e).1 (ready e).2

theorem sample (hx : Late (guess X) n x) (hy : Late (guess Y) n y)
    (v' : Late (readings G a c X Y) n v) (h : lt x y) :
    Late (rate G a c X Y) n (rising x y v h) := by
  apply PrimitiveRate.late.mpr
  refine ⟨x,zero,y,v,hx,⟨n,Nat.le_refl _,rfl⟩,hy,v',h,?_⟩
  rw [zeroAdd]
  exact (RawRatio.rising_iff h).mp rfl

private theorem recover (h : lt x y) (f : le (area x y l) v) (g : le v (area x y u)) :
    le l (rising x y v h) ∧ le (rising x y v h) u := by
  dsimp only [le,area,rising] at f g ⊢
  simp only [slide,switch,timesComm] at f g ⊢
  exact ⟨f,g⟩

def Patch (G : Graph) (a c p q l u : Value) :=
  ∀ x v, le a x → le x c → lt p x → lt x q → G x v → le l v ∧ le v u

private theorem localBlock (b : Patch G a c p q l u)
    (t : Block G a c k x y v) (hk : 0<k) (px : Sep k p x) (yq : Sep k y q) :
    le (area x y l) v ∧ le v (area x y u) := by
  let H : Graph := fun _ z => le l z ∧ le z u
  apply FreeSeam.bound (G:=H) (a:=a) (c:=c) (k:=k) (fun _ _ _ _ h => h)
  apply FreeSeam.keep t
  intro z w az zc g o xo oy e
  have pz : lt p z := by
    by_cases f : p.v*z.d<z.v*p.d
    · exact f
    exact False.elim (e.2 (CutMesh.left hk (order f) (CutMesh.right hk xo px)))
  have zq : lt z q := by
    by_cases f : z.v*q.d<q.v*z.d
    · exact f
    exact False.elim (e.1 (CutMesh.left hk oy (CutMesh.right hk (order f) yq)))
  exact ⟨az,zc,b _ _ az zc pz zq g⟩

#print axioms wide
#print axioms formed_ready
#print axioms ready
#print axioms cut
#print axioms sample

-- An exact in-band sample at every requested precision. No quotient
-- continuity, global modulus or total graph on completed points needed.
theorem often (s : Supply (readings G a c X Y))
    (b : Patch G a c p q l u) (xp : X.L p) (yq : Y.U q) (n : Nat) :
    ∃ z, Late (rate G a c X Y) n z ∧ le l z ∧ le z u := by
  obtain ⟨k,hk,m,f⟩ := RealGrid.lower xp
  obtain ⟨j,hj,r,g⟩ := RealGrid.upper yq
  obtain ⟨d,a'⟩ := cofinal k
  obtain ⟨e,c'⟩ := cofinal j
  obtain ⟨_,i,hi,S,t,_⟩ := s (n+(d+e))
  obtain ⟨o,ho,w,z⟩ := wide (GridReadout.ordered t)
  obtain ⟨a₀,h⟩ := (complete t).2 (stage i) (positive i)
  obtain ⟨b₀,B⟩ := RealGrid.synchronize t (positive i) a₀
  let N := (n+w)+((m+r)+b₀)
  obtain ⟨x,hx⟩ := RealGrid.supply X N
  obtain ⟨y,hy⟩ := RealGrid.supply Y N
  have p₁ : n+w ≤ N := Nat.le_add_right _ _
  have p₂ : (m+r)+b₀ ≤ N := Nat.le_add_left _ _
  have p₃ := Nat.le_trans (Nat.le_add_right _ _) p₂
  have p₄ := Nat.le_trans (Nat.le_add_left _ _) p₂
  have p₅ := Nat.le_trans (Nat.le_add_left _ _) p₁
  have p₆ := Nat.le_trans (Nat.le_add_right _ _) p₁
  obtain ⟨v,hv,block⟩ := B x y (lower_cutoff p₄ hx) (lower_cutoff p₄ hy)
  have s' : Late (readings G a c X Y) n v :=
    ⟨i,Nat.le_trans (Nat.le_add_right _ _) hi,S,t,a₀,
      fun w hw => ⟨h w v hw hv,h v w hv hw⟩⟩
  have xy := RelationalTail.pos ho (z x y (lower_cutoff p₅ hx) (lower_cutoff p₅ hy))
  have d' := stageLe (Nat.le_trans (Nat.le_add_left _ _) hi)
  obtain ⟨l',u'⟩ := localBlock b block (positive i)
    (promote hk (tri a' (tri (stageLe (Nat.le_add_right _ _)) d'))
      (f x (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) p₃) hx)))
    (promote hj (tri c' (tri (stageLe (Nat.le_add_left _ _)) d'))
      (g y (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) p₃) hy)))
  exact ⟨_,sample (lower_cutoff p₆ hx) (lower_cutoff p₆ hy) s' xy,recover xy l' u'⟩

theorem bracket (e : Ready (readings G a c X Y))
    (b : Patch G a c p q l u) (xp : X.L p) (yq : Y.U q) (il : lt x l) (uj : lt u y) :
    Lower (rate G a c X Y) x ∧ Upper (rate G a c X Y) y := by
  have hk := mulPos x.pos l.pos
  have hj := mulPos u.pos y.pos
  have t := mulPos (positive 1) hk
  have g := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := (ready e).2 _ t
  obtain ⟨j,h⟩ := (ready e).2 _ g
  obtain ⟨v,v',lv,_⟩ := often e.1 b xp yq i
  obtain ⟨w,w',_,wu⟩ := often e.1 b xp yq j
  exact ⟨⟨_,t,i,fun z hz => (RelationalTail.split
    (CutMesh.right hk lv (gapSep il)) z).resolve_right (f v z v' hz)⟩,
    ⟨_,g,j,fun z hz => (RelationalTail.split
      (CutMesh.left hj wu (gapSep uj)) z).resolve_left (h z w hz w')⟩⟩

#print axioms often
#print axioms bracket

-- An exact additive triple at cofinally many scales is enough, even
-- though the two accumulated values are then sampled independently.
private theorem cancel (x y : Value) :
    Same (add (add x y) (neg x)) y := by
  have e (a b : Int) : a+b+ -a=b := by rw [comm a,asc,inverse,Int.add_zero]
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [distributeLeft _ _ x.d, slide x.v,timesComm y.d x.d,timesComm (-x.v),timesNeg,
    timesComm (x.d*y.d) x.v,e,slide y.v,slide y.v,slide x.d,slide x.d,timesComm y.d x.d]

theorem agree (e : Ready (readings G a c X Y)) (f : Ready F) (w : Ready W)
    (t : Exact F (readings G a c X Y) W) :
    NamedGraph.Agree (rate G a c X Y) (formed (guess X) F (guess Y) W) := by
  obtain ⟨_,_,_,_,p,_⟩ := e.1 0
  obtain ⟨s,d⟩ := ready e
  obtain ⟨u,r⟩ := formed_ready f w (GridReadout.ordered p)
  apply (RelationalTail.same_iff s u d r).mpr
  apply JoinAudit.exact_enough s u d r
  intro n
  obtain ⟨k,hk,m,h⟩ := wide (GridReadout.ordered p)
  obtain ⟨x,hx⟩ := RealGrid.supply X (n+m)
  obtain ⟨y,hy⟩ := RealGrid.supply Y (n+m)
  have xy := RelationalTail.pos hk (h x y (lower_cutoff (Nat.le_add_left _ _) hx)
    (lower_cutoff (Nat.le_add_left _ _) hy))
  obtain ⟨l,v,hl,hv,hw⟩ := t n
  have x' := lower_cutoff (Nat.le_add_right _ _) hx
  have y' := lower_cutoff (Nat.le_add_right _ _) hy
  refine ⟨_,rising x y v xy,sample x' y' hv xy,PrimitiveRate.late.mpr
    ⟨x,l,y,_,x',hl,y',hw,xy,?_⟩,rfl⟩
  exact AdjacentSplice.same_trans ((RawRatio.rising_iff xy).mp rfl) (cancel l v).symm

theorem restriction (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c))
    (b : Span a c X Y) : Ready (readings G a c X Y) :=
  let d := RealWindow.restriction s h b
  ⟨d.1,MixedCriterion.law d.2⟩

def secant (G : Graph) (a c : Value) (Z X Y : Point) :=
  formed (guess X) (readings G a c Z X) (guess Y) (readings G a c Z Y)

theorem transport (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c))
    (b : Span a c X Y) (z : Span a c Z X) (p : Value) :
    (Lower (rate G a c X Y) p ↔ Lower (secant G a c Z X Y) p) ∧
    (Upper (rate G a c X Y) p ↔ Upper (secant G a c Z X Y) p) := by
  have e := restriction s h b
  have f := restriction s h z
  have w := restriction s h (show Span a c Z Y from
    ⟨z.1,CutHost.trans z.2.1 b.2.1,b.2.2⟩)
  exact FixedSorted.both (ready e).1 (formed_ready f w b.2.1).1
    (agree e f w (RealJoin.exact f.1 e.1)) p

#print axioms agree
#print axioms restriction
#print axioms transport
end WindowRate
