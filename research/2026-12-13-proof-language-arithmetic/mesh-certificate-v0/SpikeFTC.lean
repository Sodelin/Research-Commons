import CofinalFTC
import SeamSpike
set_option autoImplicit false
namespace SpikeFTC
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





open AdjacentSplice (Same same_trans)
open JoinAudit (zero one)
open GaugeReplay (carryLe carryLt)
open CofinalFTC (Hits)
open SeamSpike (aug)

-- A total single-valued function, with the spike at every recoding of b.
def spike (b : Value) : Graph := fun x v =>
  (Same x b ∧ v=one) ∨ (¬Same x b ∧ v=zero)

def punctured (b : Value) : Graph := fun x v => ¬Same x b ∧ v=zero
def flat : Graph := fun _ v => v=zero

theorem total (b x : Value) : ∃ v, spike b x v := by
  by_cases e : x.v*b.d=b.v*x.d
  · exact ⟨one,.inl ⟨e,rfl⟩⟩
  exact ⟨zero,.inr ⟨e,rfl⟩⟩

theorem unique (e : Same x y) (p : spike b x v) (q : spike b y w) : v=w := by
  rcases p with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases q with ⟨r,rfl⟩|⟨r,rfl⟩
  · rfl
  · exact False.elim (r (same_trans e.symm l))
  · exact False.elim (l (same_trans e r))
  rfl

theorem dense (ab : lt a b) (bc : lt b c) : Dense (punctured b) a c := by
  intro t p q at' tc pt tq
  by_cases g : t.v*b.d=b.v*t.d
  · have pb : lt p b := carryLt rfl g pt
    have bq : lt b q := carryLt g rfl tq
    obtain ⟨s,as',ps,sb⟩ : ∃ s, le a s ∧ le p s ∧ lt s b := by
      by_cases f : a.v*p.d<p.v*a.d
      · exact ⟨p,weak f,refl _,pb⟩
      exact ⟨a,refl _,order f,ab⟩
    obtain ⟨x,sx,xb⟩ := (rat b).core.left s sb
    exact ⟨x,zero,weak (tl as' sx),weak (tt xb (weak bc)),tl ps sx,tt xb (weak bq),
      (fun e => noLt (refl _) (carryLt (y:=b) e (show Same b b from rfl) xb)),rfl⟩
  exact ⟨t,zero,at',tc,pt,tq,g,rfl⟩

private theorem regular (ac : lt a c) : FreePlan.Regular flat a c := by
  apply FreePlan.continuous ac
  · exact fun t _ _ a b p q => ⟨t,zero,a,b,p,q,rfl⟩
  intro k hk
  refine ⟨1,positive 0,?_⟩
  intro x y v w _ _ _ _ hv hw _
  change v=zero at hv
  change w=zero at hw
  subst v w
  have r : ¬Sep k zero zero := fun e => noLt (refl _) (RelationalTail.pos hk e)
  exact ⟨r,r⟩

-- The auxiliary seam theorem uses literally b. Recode each coincident
-- rational tag, preserving both closed-cell membership and its weight.
theorem recode (r : OrdinaryTag.Sum (spike b) k a c v) :
    OrdinaryTag.Sum (aug b flat flat (fun t => t=one)) k a c v := by
  induction r with
  | @leaf x y t w xy h xt ty g =>
    rcases g with ⟨e,rfl⟩|⟨_,rfl⟩
    · exact .leaf xy h (carryLe rfl e xt) (carryLe e rfl ty) (.inr ⟨rfl,rfl⟩)
    apply OrdinaryTag.Sum.leaf xy h xt ty
    apply Or.inl
    by_cases f : t.v*b.d<b.v*t.d
    · exact .inl ⟨weak f,rfl⟩
    exact .inr ⟨order f,rfl⟩
  | join _ _ p q => exact .join p q

theorem integral (ab : lt a b) (bc : lt b c) :
    Supply (ordinary (spike b) a c) ∧ IsCut (ordinary (spike b) a c) := by
  have s : Supply (ordinary (spike b) a c) := by
    apply OrdinaryTag.supply.mpr
    refine ⟨tt ab (weak bc),?_⟩
    intro t p q at' tc pt tq
    obtain ⟨w,h⟩ := total b t
    exact ⟨t,w,at',tc,pt,tq,h⟩
  have g : SeamSpike.Bounded (fun t => t=one) :=
    ⟨one,one,fun _ h => h.symm ▸ And.intro (refl _) (refl _)⟩
  have e := SeamSpike.stable (regular ab) (regular bc) g
  have f (n : Nat) (z : Value) (p : Late (ordinary (spike b) a c) n z) :
      Late (base (aug b flat flat (fun t => t=one)) a c) n z := by
    obtain ⟨i,ni,r⟩ := p
    exact OrdinaryTag.include_late ⟨i,ni,recode r⟩
  refine ⟨s,CleanCut.cut s ?_⟩
  intro k hk
  obtain ⟨n,p⟩ := e k hk
  exact ⟨n,fun x y hx hy => p x y (f n x hx) (f n y hy)⟩

#print axioms total
#print axioms unique
#print axioms dense
#print axioms recode
#print axioms integral

-- No bracket of width strictly below one can cover the raw graph here.
theorem not_thin (ab : lt a b) (bc : lt b c) :
    ¬ ThinAt (spike b) a c (rat b) := by
  intro f
  obtain ⟨l,u,⟨p,q,h,g,t⟩,small⟩ := f 1 (positive 0)
  have u' := (t b one (weak ab) (weak bc) h g (.inl ⟨rfl,rfl⟩)).2
  obtain ⟨x,y,ax,xc,px,xq,e⟩ := dense ab bc b p q (weak ab) (weak bc) h g
  obtain ⟨e,rfl⟩ := e
  have l' := (t x zero ax xc px xq (.inr ⟨e,rfl⟩)).1
  exact small (CutMesh.left (positive 0) l' (CutMesh.right (positive 0) u'
    (show Sep 1 zero one by unfold RelationalTail.Sep zero one; decide)))

theorem limit (ab : lt a b) (bc : lt b c) (T : Point) :
    Limit (spike b) a c T (rat zero) := by
  obtain ⟨s,h⟩ := integral ab bc
  apply CofinalFTC.sufficient s h
  intro l u vl vu
  obtain ⟨p,tp⟩ := T.left
  obtain ⟨q,tq⟩ := T.right
  refine ⟨punctured b,dense ab bc,CofinalFTC.subset (fun _ _ _ _ e => .inr e),p,q,tp,tq,?_⟩
  rintro _ _ _ _ _ _ ⟨_,rfl⟩
  exact ⟨weak vl,weak vu⟩

-- In fact every represented interval has the exact zero quotient cut.
theorem hits (ab : lt a b) (bc : lt b c) (d : Span a c X Y) :
    Hits (rate (spike b) a c X Y) zero zero := by
  obtain ⟨p,xp⟩ := X.left
  obtain ⟨q,yq⟩ := Y.right
  have g : WindowRate.Patch (punctured b) a c p q zero zero := by
    rintro _ _ _ _ _ _ ⟨_,rfl⟩
    exact ⟨refl _,refl _⟩
  have i : CofinalFTC.Included (punctured b) (spike b) a c :=
    CofinalFTC.subset (fun _ _ _ _ e => .inr e)
  intro n
  obtain ⟨v,t,h⟩ := WindowRate.often (RealWindow.supply (dense ab bc) d) g xp yq n
  exact ⟨v,CofinalFTC.transfer i t,h⟩

theorem tests (ab : lt a b) (bc : lt b c) (d : Span a c X Y) (p : Value) :
    (Lower (rate (spike b) a c X Y) p ↔ lt p zero) ∧
    (Upper (rate (spike b) a c X Y) p ↔ lt zero p) := by
  obtain ⟨s,h⟩ := integral ab bc
  obtain ⟨u,t⟩ := WindowRate.ready (WindowRate.restriction s h d)
  obtain ⟨f,g⟩ := RealGrid.ready (rat zero)
  have j := hits ab bc d
  have e := (RelationalTail.same_iff u f t g).mpr (JoinAudit.exact_enough u f t g (by
    intro n
    obtain ⟨z,z',l,r⟩ := j n
    exact ⟨z,zero,z',RealGrid.fixed zero n,anti r l⟩))
  obtain ⟨i,o⟩ := FixedSorted.both u f e p
  exact ⟨i.trans (RealGrid.tests (rat zero) p).1,o.trans (RealGrid.tests (rat zero) p).2⟩

theorem secants (ab : lt a b) (bc : lt b c) (d : Span a c X Y) (z : Span a c Z X) (p : Value) :
    (Lower (secant (spike b) a c Z X Y) p ↔ lt p zero) ∧
    (Upper (secant (spike b) a c Z X Y) p ↔ lt zero p) := by
  obtain ⟨s,h⟩ := integral ab bc
  obtain ⟨l,u⟩ := WindowRate.transport s h d z p
  exact ⟨l.symm.trans (tests ab bc d p).1,u.symm.trans (tests ab bc d p).2⟩

#print axioms not_thin
#print axioms limit
#print axioms hits
#print axioms tests
#print axioms secants

-- This is not a vacuous endpoint filter, and the actual value at the
-- center is not a derivative. Find a positive right window in every tube.
theorem mismatch (ab : lt a b) (bc : lt b c) :
    spike b b one ∧ ¬ Limit (spike b) a c (rat b) (rat one) := by
  refine ⟨.inl ⟨rfl,rfl⟩,?_⟩
  intro bad
  have lo : lt zero one := by unfold lt zero one; decide
  obtain ⟨_,u⟩ := (rat one).right
  obtain ⟨k,hk,t⟩ := MetricChart.slack (RealGrid.supply (rat one))
    (RealGrid.lower (show (rat one).L zero from lo)) (RealGrid.upper u)
  obtain ⟨m,hm,f⟩ := bad k hk
  obtain ⟨p,q,lp,uq,e⟩ := MetricProbe.tight (RealGrid.supply (rat b))
    (RealGrid.ready (rat b)).2 hm
  have pb : lt p b := (RealGrid.tests (rat b) p).1.mp lp
  have bq : lt b q := (RealGrid.tests (rat b) q).2.mp uq
  obtain ⟨r,rc,rq,w⟩ := BoundedSeam.smaller c q
  have br : lt b r := w.elim (fun h => h.symm ▸ bc) (fun h => h.symm ▸ bq)
  obtain ⟨x,bx,xr⟩ := (rat r).core.left b br
  have span : Span a c (rat b) (rat x) :=
    ⟨fun _ g => tt g (weak ab),CutHost.embed.mpr bx,fun _ g => tl (weak (tt xr rc)) g⟩
  have tx := e (guess (rat x))
    (RealGrid.lower (show (rat x).L p from tt pb (weak bx)))
    (RealGrid.upper (show (rat x).U q from tt xr rq))
  have t' := (t _ (f _ _ span (e _ lp uq) tx).1).1
  exact noLt (refl _) ((tests ab bc span zero).1.mp t')

#print axioms mismatch
end SpikeFTC
