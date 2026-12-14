import ClosureTag
import MeshEndpoint
set_option autoImplicit false
namespace ClosureEndpoint
open ClosureTag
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

open AdjacentSplice (delta Same)
open RelationalTail (Sep)

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d


open CutHost (Point value)
open RationalDensity (InDomain Thin values)
variable {G : Graph} {X Y Z : Point}

private theorem larger (p q : Value) (f : X.L p) (g : X.L q) :
    ∃ z, le p z ∧ le q z ∧ X.L z := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨q,weak h,refl _,g⟩
  exact ⟨p,refl _,order h,f⟩

private theorem smaller (p q : Value) (f : X.U p) (g : X.U q) :
    ∃ z, le z p ∧ le z q ∧ X.U z := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨p,refl _,weak h,f⟩
  exact ⟨q,order h,refl _,g⟩

-- A canonical graph point at each completed argument; no choice at
-- individual scales, no compactness and no global uniform modulus.
theorem total (ac : le a c) (d : Dense G a c) (u : Thin G a c)
    (h : Inside a c X) : ∃ Y, Adheres G a c X Y := by
  have j : InDomain a c X.L X.U := ⟨X.core,h⟩
  have r := RationalDensity.tests ac d u j
  let Y := value (CleanCut.cut (RationalDensity.supply u j) (RationalDensity.cauchy ac d j))
  refine ⟨Y,?_⟩
  intro p q l v hp hq hl hv
  obtain ⟨_,_,⟨p₁,q₁,h₁,g₁,t⟩,e⟩ := (r l).1.mp hl
  obtain ⟨_,_,⟨p₂,q₂,h₂,g₂,s⟩,f⟩ := (r v).2.mp hv
  obtain ⟨i,pi,hp',li⟩ := larger p p₁ hp h₁
  obtain ⟨o,oq,hq',uo⟩ := smaller q q₁ hq g₁
  obtain ⟨m,im,pm,lm⟩ := larger i p₂ li h₂
  obtain ⟨n,no,nq,un⟩ := smaller o q₂ uo g₂
  obtain ⟨x,ax,xc,mx,xn,_⟩ := IntrinsicCharts.common ac X.core h.1 h.2 lm un lm un
  obtain ⟨z,w,az,zc,mz,zn,g⟩ := d x m n ax xc mx xn
  have iz := tl im mz
  have zo := tt zn no
  exact ⟨z,w,az,zc,g,tl pi iz,tt zo oq,tt e (t z w az zc (tl hp' iz) (tt zo hq') g).1,
    tl (s z w az zc (tl pm mz) (tt zn nq) g).2 f⟩

private theorem disjoint (u : Thin G a c) (h : Inside a c X) (w : Adheres G a c X Y)
    (z : Adheres G a c X Z) (l : Y.L p) (r : Z.U p) : False := by
  obtain ⟨q,pq,yq⟩ := Y.core.left p l
  have k := mulPos p.pos q.pos
  obtain ⟨_,_,⟨i,j,xi,xj,b⟩,s⟩ := u X.L X.U ⟨X.core,h⟩ _ k
  obtain ⟨_,t⟩ := Y.right
  obtain ⟨_,e⟩ := Z.left
  obtain ⟨x,v,ax,xc,g,ix,xj',qv,_⟩ := w _ _ _ _ xi xj yq t
  obtain ⟨y,o,ay,yc,f,iy,yj,_,op⟩ := z _ _ _ _ xi xj e r
  exact s (CutMesh.left k (weak (tl (b y o ay yc iy yj f).1 op))
    (CutMesh.right k (weak (tt qv (b x v ax xc ix xj' g).2)) (gapSep pq)))

theorem unique (u : Thin G a c) (h : Inside a c X) (w : Adheres G a c X Y)
    (z : Adheres G a c X Z) (p : Value) : (Y.L p ↔ Z.L p) ∧ (Y.U p ↔ Z.U p) := by
  constructor
  · constructor
    · intro l
      obtain ⟨q,pq,yq⟩ := Y.core.left _ l
      exact (Z.core.locate p q pq).resolve_right (disjoint u h w z yq)
    intro l
    obtain ⟨q,pq,zq⟩ := Z.core.left _ l
    exact (Y.core.locate p q pq).resolve_right (disjoint u h z w zq)
  constructor
  · intro r
    obtain ⟨q,qp,yq⟩ := Y.core.right _ r
    exact (Z.core.locate q p qp).resolve_left (fun l => disjoint u h z w l yq)
  intro r
  obtain ⟨q,qp,zq⟩ := Z.core.right _ r
  exact (Y.core.locate q p qp).resolve_left (fun l => disjoint u h w z l zq)

#print axioms total
#print axioms unique

open NamedGraph (Agree constant)
open NamedContinuity (Center)
open RateGate (Ready)
open IntrinsicReal (acc)
open GaugeBar (Bar)

theorem ready (ac : lt a c) (d : Dense G a c) (u : Uniform G a c) :
    Ready (completed G a c) ∧ ∀ p, (Lower (completed G a c) p ↔ Lower (base G a c) p) ∧
      (Upper (completed G a c) p ↔ Upper (base G a c) p) := by
  have s := OrdinaryTag.supply.mpr ⟨ac,d⟩
  have b := MixedMesh.cauchy (weak ac) u
  have c' := (OrdinarySqueeze.criterion ac).mpr
    ⟨OrdinarySqueeze.promote s,CleanCut.cut (OrdinarySqueeze.promote s) b⟩
  obtain ⟨f,g⟩ := ClosureTag.criterion.mpr c'
  refine ⟨⟨f,MixedCriterion.law g⟩,?_⟩
  intro p
  obtain ⟨l,r⟩ := ClosureTag.agreement s c'.2 p
  obtain ⟨m,n⟩ := OrdinarySqueeze.agreement s c'.2 p
  exact ⟨l.trans m,r.trans n⟩

-- Bar is needed only in this comparison to the intrinsic accumulation.
-- The boundary c is rational; its representative T is arbitrary.
theorem endpoint {T : Family} (ac : lt a c) (bar : Bar a c) (d : Dense G a c)
    (u : Uniform G a c) (ct : Center a c T) (tc : Agree T (constant c)) :
    let r := RationalDensity.frame ac bar d (RationalDensity.thin (weak ac) d u)
    Ready (completed G a c) ∧ Ready (acc r T) ∧ Agree (completed G a c) (acc r T) := by
  obtain ⟨s,w⟩ := ready ac d u
  obtain ⟨t,z⟩ := MeshEndpoint.endpoint ac bar d u ct tc
  exact ⟨s,t,(RelationalTail.same_iff s.1 t.1 s.2 t.2).mpr
    (fun p => ((w p).1.trans (MeshIntrinsic.tests (weak ac) bar d u p).1).trans (z p).1.symm)⟩

#print axioms ready
#print axioms endpoint
end ClosureEndpoint
