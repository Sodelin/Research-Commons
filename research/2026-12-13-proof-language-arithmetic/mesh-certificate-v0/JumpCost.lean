import BoundedSeam
import SideCost
set_option autoImplicit false
namespace JumpCost
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open CutAudit (lt Core)
open IntrinsicGauge (Assignment)
open BoundedSeam (Bounded)
open NeutralSeam (AtSeam)
open MovingWindow (atom)
open RateMarkov (zero)
open NamedGraph (constant)
open CutHost (rat name name_exact)
open RelationalTail (Supply Cauchy Lower Upper Sep)
open WindowSlope (le)
variable {a b c x y : Value}

def jump (b : Value) : Assignment := fun L _ Y =>
  (L b ∧ Y=constant (atom 1)) ∨ (¬L b ∧ Y=constant zero)

def Decide (a b c : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt c y → U y) → L b ∨ ¬L b

private theorem fixed (x : Value) : Supply (constant x) ∧ Cauchy (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_⟩
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,e⟩ ⟨_,_,d⟩ h
  change y=x at e
  change z=x at d
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

private theorem bounds (h : lt x y) : Lower (constant y) x ∧ Upper (constant x) y := by
  constructor <;> refine ⟨_,mulPos x.pos y.pos,0,?_⟩
  · rintro z ⟨_,_,e⟩
    change z=y at e
    rw [e];exact gapSep h
  rintro z ⟨_,_,e⟩
  change z=x at e
  rw [e];exact gapSep h

theorem criterion : Bounded (jump b) a b c ↔ Decide a b c := by
  constructor
  · rintro ⟨p,q,v,w,pb,bq,g⟩ L U d lo hi
    rcases d.locate b q bq with h|uq
    · exact .inl h
    rcases d.locate p b pb with lp|ub
    · obtain ⟨_,h,_⟩ := g L U d lo hi lp uq
      exact h.imp And.left And.left
    exact .inr (fun e => d.apart _ e ub)
  intro h
  obtain ⟨p,pb⟩ := (rat b).left
  obtain ⟨q,bq⟩ := (rat b).right
  refine ⟨p,q,atom (-1),atom 2,pb,bq,?_⟩
  intro L U d lo hi _ _
  rcases h L U d lo hi with y|n
  · exact ⟨_,.inl ⟨y,rfl⟩,(fixed _).1,(fixed _).2,
      (bounds (show lt (atom (-1)) (atom 1) by unfold lt;decide)).1,
      (bounds (show lt (atom 1) (atom 2) by unfold lt;decide)).2⟩
  exact ⟨_,.inr ⟨n,rfl⟩,(fixed _).1,(fixed _).2,
      (bounds (show lt (atom (-1)) zero by unfold lt;decide)).1,
      (bounds (show lt zero (atom 2) by unfold lt;decide)).2⟩

theorem cost (az : le a zero) (oc : le (atom 1) c)
    (h : Bounded (jump zero) a zero c) : SideCost.LPO := by
  apply SideCost.cost
  intro L U d lo hi
  have lo' : ∀ x, lt x a → L x := fun x e => lo x (by
    have f := ltScale zero.pos e
    have g := scale x.pos az
    apply ltUnscale a.pos
    simp only [slide,timesComm,switch] at f g ⊢
    exact tri f g)
  have hi' : ∀ y, lt c y → U y := fun y e => hi y (by
    have f := scale y.pos oc
    have g := ltScale (atom 1).pos e
    apply ltUnscale c.pos
    simp only [slide,timesComm,switch] at f g ⊢
    exact weakStrict f g)
  rcases criterion.mp h L U d lo' hi' with l|n
  · exact .inr (.inl l)
  exact .inr (.inr ⟨n,fun e => by obtain ⟨x,xz,u⟩ := d.right _ e; exact d.apart x (lo x xz) u⟩)

#print axioms criterion
#print axioms cost

private theorem tt {z : Value} (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

theorem discontinuous (ab : le a b) (bc : lt b c) : ¬AtSeam (jump b) a b c := by
  rintro ⟨Y,hy,_,_,g⟩
  rcases hy with ⟨e,_⟩|⟨_,rfl⟩
  · exact noLt (refl _) e
  obtain ⟨p,q,v,w,k⟩ := g (atom (-1)) (atom 1)
    (bounds (show lt (atom (-1)) zero by unfold lt;decide)).1
    (bounds (show lt zero (atom 1) by unfold lt;decide)).2
  have ex := (name_exact (rat b)).2.2
  have pb : lt p b := (ex p).1.mp v
  have bq : lt b q := (ex q).2.mp w
  have gap : ∃ z, lt b z ∧ lt z q ∧ lt z c := by
    by_cases qc : q.v*c.d<c.v*q.d
    · obtain ⟨z,zq,bz⟩ := (rat b).core.right q bq
      exact ⟨z,bz,zq,tt zq (weak qc)⟩
    obtain ⟨z,zc,bz⟩ := (rat b).core.right c bc
    exact ⟨z,bz,tt zc (order qc),zc⟩
  obtain ⟨z,bz,zq,zc⟩ := gap
  obtain ⟨Z,hZ,_,_,_,u⟩ := k _ _ (rat z).core
    (fun _ t => tt (tt t ab) (weak bz)) (fun _ t => tt zc (weak t)) (tt pb (weak bz)) zq
  rcases hZ with ⟨_,rfl⟩|⟨n,_⟩
  · obtain ⟨_,hp,n,f⟩ := u
    exact noLt (refl _) (RelationalTail.pos hp (f (atom 1) ⟨n,Nat.le_refl _,rfl⟩))
  exact n bz

#print axioms discontinuous
end JumpCost
