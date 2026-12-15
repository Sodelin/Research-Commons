import IntrinsicAffinePull
import PolynomialAffineCollapse1520
set_option autoImplicit false
namespace CollapsedAffinePull
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open CutHost (Point)
open ClosureTag (Inside)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RealLinear (mul)
open PolynomialAffineCompiler (affine)
open CanonicalAffinePull (pull)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open RelationalTail (Supply)
open MovingWindow (atom)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
variable {a b r s : Value} {G : Graph}

def CenterTag (G : Graph) (r : Value) := ∃ z w,G z w ∧ Same z r

private theorem zero_scale (h : s.v=0) (x : Value) : Same (mul x s) (atom 0) := by
  dsimp only [Same,mul,atom]
  rw [h,Int.mul_zero,zeroTimes,zeroTimes]

private theorem zero_affine (h : s.v=0) (x r : Value) : Same (affine r s x) r := by
  dsimp only [Same,affine,add,mul,AdjacentSplice.plus]
  rw [h,Int.mul_zero,zeroTimes,Int.add_zero,slide r.v,timesComm r.d (x.d*s.d)]

/-- No degenerate target integral is assumed: a single actual target tag
    in the collapsed coordinate's rational alias class supplies the source. -/
theorem pointwise (h : s.v=0) (t w : Value) :
    pull r s G t w ↔ CenterTag G r ∧ Same w (atom 0) := by
  constructor
  · rintro ⟨u,z,g,e,f⟩
    exact ⟨⟨z,u,g,same_trans e (zero_affine h t r)⟩,same_trans f (zero_scale h u)⟩
  · rintro ⟨⟨z,u,g,e⟩,f⟩
    exact ⟨u,z,g,same_trans e (zero_affine h t r).symm,same_trans f (zero_scale h u).symm⟩

private theorem some_tag {H : Graph} {k : Int} {x y v : Value} (p : Sum H k x y v) :
    ∃ t w,H t w := by
  induction p with
  | @leaf x y t v _ _ _ _ h => exact ⟨t,v,h⟩
  | join _ _ p _ => exact p

theorem supply_iff (h : s.v=0) (ab : lt a b) :
    Supply (ordinary (pull r s G) a b) ↔ CenterTag G r := by
  constructor
  · intro S
    obtain ⟨v,i,ni,p⟩ := S 0
    obtain ⟨t,w,g⟩ := some_tag p
    exact ((pointwise h t w).mp g).1
  · intro z
    have d : Dense (pull r s G) a b :=
      fun x _ _ ax xb q p=>⟨x,atom 0,ax,xb,q,p,(pointwise h x (atom 0)).mpr ⟨z,rfl⟩⟩
    exact OrdinaryTag.supply.mpr ⟨ab,d⟩

private theorem retag {H K : Graph} {x y v : Value} {k : Int}
    (e : ∀ t w,H t w → K t w) (p : Sum H k x y v) : Sum K k x y v := by
  induction p with
  | leaf a b c d h => exact .leaf a b c d (e _ _ h)
  | join _ _ r s => exact .join r s

theorem integrable (h : s.v=0) (ab : lt a b) (t : CenterTag G r) :
    Integrates (pull r s G) a b := by
  let F := OrdinaryDenseEdits.flat (atom 0)
  have g := OneSidedTagObstruction.flat_integrates ab (atom 0)
  have q : AffineTaggedTransport.MonotoneMatch (ordinary (pull r s G) a b) (ordinary F a b) := by
    intro n
    refine ⟨n,?_⟩
    rintro v ⟨i,p,e⟩
    exact ⟨v,⟨i,p,retag (fun t w h'=>((pointwise h t w).mp h').2) e⟩,rfl⟩
  have e := AffineTaggedTransport.agree_match (MixedCriterion.law g.2) q
  have s := (supply_iff h ab).mpr t
  exact ⟨s,CleanCut.cut s (NamedGraph.trans g.1 e ⟨e.2,e.1⟩).1⟩

theorem exact_zero (h : s.v=0) (ab : lt a b) (t : CenterTag G r)
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (pull r s G) x y) (constant (atom 0)) := by
  let F := PolynomialPrimitiveBuilder.graph []
  have g := PolynomialPrimitiveBuilder.integrable (atom 0) [] ab
  have z := PolynomialAffineCollapse.collapsed r (atom 0) [] ab x y
  have fs := IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) (atom 0)) (G:=F) g x y
  have e : IntrinsicWindowTransport.Inclusion (pull r s G) F a b :=
    fun t w _ _ h'=>((pointwise h t w).mp h').2.symm
  exact NamedGraph.trans fs.1
    (IntrinsicWindowTransport.grow (refl _) (refl _) e (integrable h ab t) g x y) z

#print axioms pointwise
#print axioms supply_iff
#print axioms integrable
#print axioms exact_zero
end CollapsedAffinePull
