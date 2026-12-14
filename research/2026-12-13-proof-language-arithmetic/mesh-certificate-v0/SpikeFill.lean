import SpikeHull
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)

theorem hull_ready (e : Span a b X Y) :
    Ready (ordinary (hull F a b) X Y) ↔ Ready (ordinary F X Y) := by
  constructor
  · intro h
    have s : Supply (ordinary F X Y) := by
      intro n
      obtain ⟨v,i,g,p⟩ := h.1 (n+cutoff (atom 0) (stage 0))
      obtain ⟨w,t,_⟩ := simulate (positive 0) (Nat.le_trans (Nat.le_add_left _ _) g) e p
      exact ⟨w,i,Nat.le_trans (Nat.le_add_right _ _) g,t⟩
    exact (transfer (inside_level _ _ _) s h.2).1
  intro h
  exact ⟨Path.supplies (inside_level _ _ _) h.1,hull_cauchy e h.2⟩

theorem residual (h : Ready (ordinary F (rat a) (rat b)))
    (x : Inside a b X) (y : Inside a b Y) :
    Ready (signed F a b X Y) ∧ Ready (signed (hull F a b) a b X Y) ∧
    Agree (signed F a b X Y) (signed (hull F a b) a b X Y) ∧
    ∀ z, (Lower (signed F a b X Y) z ↔ Lower (signed (hull F a b) a b X Y) z) ∧
         (Upper (signed F a b X Y) z ↔ Upper (signed (hull F a b) a b X Y) z) :=
  Path.transfer (inside_level _ _ _) h.1
    (hull_cauchy ⟨fun _ i => i,CutHost.embed.mpr (Path.window h.1),fun _ i => i⟩ h.2) x y

-- Applying the same filling rule a second time creates no new pairs.
theorem idempotent : hull (hull F a b) a b T Z ↔ hull F a b T Z := by
  refine ⟨?_,fun i => .inl i⟩
  rintro (g|⟨t,h⟩)
  · exact g
  refine .inr ⟨t,?_⟩
  intro X Y e i j hj
  have d := mulPos (positive 1) hj
  obtain ⟨V,W,s,r,u⟩ := h X Y e i _ d
  obtain ⟨A,o,B,p,q⟩ := within d e s r
  exact ⟨A,B,o,p,relax (triangle u q) (asle (half_allowance hj))⟩

-- Each neighbourhood of a closed-cell tag meets the strict interior
-- in a nonempty rational interval, even when the tag is an endpoint.
theorem slit (xy : less X Y) (t : Tagged X T Y) (l : T.L p) (r : T.U q) :
    ∃ u v, X.U u ∧ le p u ∧ lt u v ∧ le v q ∧ Y.L v := by
  obtain ⟨i,pi,f⟩ := T.core.left _ l
  obtain ⟨j,jq,g⟩ := T.core.right _ r
  have yp := (Y.core.locate _ _ pi).resolve_right (fun h => T.core.apart _ f (t.2 _ h))
  have xq := (X.core.locate _ _ jq).resolve_left (fun h => T.core.apart _ (t.1 _ h) g)
  obtain ⟨u,uq,xu⟩ := X.core.right _ xq
  obtain ⟨z,xz,yz⟩ := xy
  obtain ⟨w,xw,yw,wq⟩ : ∃ w, X.U w ∧ Y.L w ∧ lt w q := by
    by_cases h : z.v*u.d<u.v*z.d
    · exact ⟨z,xz,yz,TubePatch.smaller h (weak uq)⟩
    exact ⟨u,xu,CutAudit.down Y.core (order h) yz,uq⟩
  obtain ⟨m,xm,pm,ym,mq⟩ : ∃ m, X.U m ∧ le p m ∧ Y.L m ∧ lt m q := by
    by_cases h : w.v*p.d<p.v*w.d
    · exact ⟨p,CutAudit.up X.core (weak h) xw,refl _,yp,CutAudit.separated T.core l r⟩
    exact ⟨w,xw,order h,yw,wq⟩
  obtain ⟨v,mv,yv⟩ := Y.core.left _ ym
  by_cases h : v.v*q.d<q.v*v.d
  · exact ⟨m,v,xm,pm,mv,weak h,yv⟩
  exact ⟨m,q,xm,pm,mq,refl _,CutAudit.down Y.core (order h) yv⟩

-- Local vertical trapping, using no common radius, uniformity or
-- preselected function. It suffices only where a new tag is needed.
def LimitAt (F : Data) (a b : Value) (T Z : Point) :=
  ∀ j, ∀ hj : 0<j, ∃ p q, T.L p ∧ T.U q ∧
    ∀ V W, Inside a b V → V.L p → V.U q → F V W → Radius Z W (unit hj)

theorem fill (s : Supply (ordinary F (rat a) (rat b))) (t : Inside a b T)
    (h : LimitAt F a b T Z) : hull F a b T Z := by
  refine .inr ⟨t,?_⟩
  intro X Y e d j hj
  obtain ⟨p,q,l,r,g⟩ := h j hj
  obtain ⟨u,v,xu,pu,uv,vq,yv⟩ := slit e.2.1 d l r
  obtain ⟨V,W,a',b',f⟩ := Path.interior_tag (Path.supply s e) xu uv yv
  have tag : Tagged X V Y := ⟨fun _ i =>
    CutAudit.down V.core (weak (CutAudit.separated X.core i xu)) a',
    fun _ i => CutAudit.up V.core (weak (CutAudit.separated Y.core yv i)) b'⟩
  exact ⟨V,W,tag,f,g _ _ ⟨fun _ i => tag.1 _ (e.1 _ i),fun _ i => tag.2 _ (e.2.2 _ i)⟩
    (CutAudit.down V.core pu a') (CutAudit.up V.core vq b') f⟩

#print axioms hull_ready
#print axioms residual
#print axioms idempotent
#print axioms slit
#print axioms fill
end Spike.Stack
