import PointBracket
import RationalAnchor
set_option autoImplicit false
namespace PointCoherence
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Below Sep Lower Upper)
open SignedOrderCore PairArithmetic
open CutAudit (Core lt)
open WindowSlope (le)
open AnchoredMean (tilt tilted)
open ReverseLocal (atPoint)
open NamedGraph (Agree constant)
variable {P : Value → Family} {G : Value → Value → Prop} {a b x l f g : Value}
variable {k : Int} {L U : Value → Prop} {X M : Family}

theorem shift_iff :
    Sep k (tilt x l f) (tilt x l g) ↔ Sep k f g := by
  apply CenterTilt.left_iff.trans
  dsimp only [RelationalTail.Sep,WindowSlope.area,AdjacentSplice.delta,EndpointMotion.add,
    AdjacentSplice.plus,OrientedCut.neg]
  rw [diag,zeroTimes,zeroTimes,Int.sub_eq_add_neg (a:=_*(x.d*x.d*l.d)),Int.neg_zero,
    Int.add_zero,timesComm (-f.v),timesNeg,timesComm g.d f.v,←Int.sub_eq_add_neg,
    timesComm (g.v*_ - _),switch k (x.d*x.d*l.d),timesComm g.d f.d]
  exact ⟨unscale (mulPos (mulPos x.pos x.pos) l.pos),scale (mulPos (mulPos x.pos x.pos) l.pos)⟩

theorem unshift (h : Cauchy (tilted P l x)) : Cauchy (atPoint P x) := by
  intro j hj
  obtain ⟨n,t⟩ := h j hj
  refine ⟨n,?_⟩
  rintro u v ⟨i,si,pu⟩ ⟨k,sk,pv⟩ e
  exact t (tilt x l u) (tilt x l v) ⟨i,si,u,pu,rfl⟩ ⟨k,sk,v,pv,rfl⟩
    (shift_iff.mpr e)

private theorem tl {p q r : Value} (h : lt p q) (e : le q r) : lt p r := by
  have u := ltScale r.pos h
  have v := scale p.pos e
  apply ltUnscale q.pos
  simp only [slide,timesComm,switch] at u v ⊢
  exact tri u v

private theorem tr {p q r : Value} (h : le p q) (e : lt q r) : lt p r := by
  have u := scale r.pos h
  have v := ltScale p.pos e
  apply ltUnscale q.pos
  simp only [slide,timesComm,switch] at u v ⊢
  exact weakStrict u v

theorem rational (x : Value) :
    ∃ L U, Core L U ∧ (∀ t, L t ↔ lt t x) ∧ (∀ t, U t ↔ lt x t) := by
  have s : Supply (constant x) := fun n => ⟨x,n,Nat.le_refl _,rfl⟩
  have c : Cauchy (constant x) := by
    intro j hj
    refine ⟨0,?_⟩
    rintro u v ⟨_,_,p⟩ ⟨_,_,q⟩ e
    change u=x at p
    change v=x at q
    rw [p,q] at e
    exact noLt (refl _) (RelationalTail.pos hj e)
  have t := CleanCut.cut s c
  have f := RationalAnchor.strict (F:=constant x) (q:=x)
    (fun n => ⟨x,⟨n,Nat.le_refl _,rfl⟩,rfl⟩) c
  exact ⟨Lower (constant x),Upper (constant x),
    ⟨fun _ => RelationalTail.disjoint s,t.located,t.rounded_lower,t.rounded_upper⟩,
    fun t => (f t).1,fun t => (f t).2⟩

theorem lock (h : CenteredGraph.Pointwise P G a b) (ax : le a x) (xb : le x b) :
    ∃ l M, Supply M ∧ Agree (tilted P l x) M := by
  obtain ⟨L,U,c,left,right⟩ := rational x
  obtain ⟨_,_,_,⟨l,t⟩,_,_,p,_⟩ := h L U c
    (fun z e => (left z).mpr (tl e ax)) (fun z e => (right z).mpr (tr xb e))
  obtain ⟨a',b',M,r,s,sm,u,v⟩ := p l t
  exact ⟨l,M,sm,(u x ax ((left _).mp r) (fun e => noLt (refl _) ((right x).mp e))),
    (v x xb ((right _).mp s) (fun e => noLt (refl _) ((left x).mp e)))⟩

theorem cauchy (h : CenteredGraph.Pointwise P G a b) (ax : le a x) (xb : le x b) :
    Cauchy (atPoint P x) := by
  obtain ⟨_,_,s,f,g⟩ := lock h ax xb
  exact unshift (WeakAnchored.through s f g)

theorem cut (h : CenteredGraph.Pointwise P G a b) (ax : le a x) (xb : le x b)
    (s : Supply (atPoint P x)) : CutShape.IsCut (atPoint P x) :=
  CleanCut.cut s (cauchy h ax xb)

-- At a rational coincidence, only one common tilt bound on both sides
-- is needed. The abscissa X must be supplied but need not be Cauchy.
theorem center_cauchy {u : Value}
    (sp : Supply (atPoint P x)) (sx : Supply X)
    (left : CenterTilt.Bracket False (constant x) (atPoint P x) X M l u)
    (right : CenterTilt.Bracket False X M (constant x) (atPoint P x) l u) : Cauchy M := by
  have s : Supply (tilted P l x) := by
    intro n
    obtain ⟨f,i,k,g⟩ := sp n
    exact ⟨_,i,k,f,g,rfl⟩
  have c : Cauchy (CenterTilt.center X M l) := WeakAnchored.through s
    (CenterTilt.lower right (CenterTilt.middle X M l) (CenterTilt.edge P x l)).1
    (CenterTilt.lower left (CenterTilt.edge P x l) (CenterTilt.middle X M l)).1
  intro j hj
  obtain ⟨n,t⟩ := c j hj
  obtain ⟨z,h⟩ := sx n
  refine ⟨n,?_⟩
  intro y w i k e
  exact t (tilt z l y) (tilt z l w) ⟨n,Nat.le_refl _,z,y,h,i,rfl⟩
    ⟨n,Nat.le_refl _,z,w,h,k,rfl⟩ (shift_iff.mpr e)

#print axioms center_cauchy
#print axioms shift_iff
#print axioms unshift
#print axioms rational
#print axioms lock
#print axioms cauchy
#print axioms cut
end PointCoherence
