import RepresentedAffinePoint
import PolynomialAffineCollapse1520
set_option autoImplicit false
namespace RepresentedAffineComposition
open ModulusZone (Value)
open CutHost (Point)
open RealGrid (guess)
open RepresentedAffinePoint (graph point ready late guess_exact)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
open PolynomialAffineCompiler (affine)
open NamedGraph (Agree)
open RelationalTail (Family)
open CalibrationCharacterization (Ready)
open SignedOrderCore PairArithmetic

theorem rational_comp (r s u v x : Value) :
    Same (affine r s (affine u v x)) (affine (affine r s u) (mul v s) x) := by
  dsimp only [Same,affine,add,mul,AdjacentSplice.plus]
  simp only [timesComm,slide,switch,distribute,distributeLeft,asc]

theorem names_comp (r s u v : Value) {F : Family} (f : Ready F) :
    Agree (graph r s (graph u v F)) (graph (affine r s u) (mul v s) F) := by
  have p := ready r s (ready u v f)
  have q := ready (affine r s u) (mul v s) f
  apply (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
  apply JoinAudit.exact_enough p.1 q.1 p.2 q.2
  intro n
  obtain ⟨x,h⟩ := f.1 n
  exact ⟨_,_,late.mpr ⟨_,late.mpr ⟨x,h,rfl⟩,rfl⟩,
    late.mpr ⟨x,h,rfl⟩,rational_comp r s u v x⟩

theorem points_comp (r s u v : Value) (X : Point) :
    CutHost.Same (point r s (point u v X)) (point (affine r s u) (mul v s) X) := by
  let Y := point u v X
  let A := point r s Y
  let B := point (affine r s u) (mul v s) X
  have f := RealGrid.ready X
  have h := NamedGraph.trans (ready r s (RealGrid.ready Y)).1 (guess_exact r s Y)
    (RepresentedAffinePoint.congr r s (guess_exact u v X))
  have g := NamedGraph.trans (ready r s (ready u v f)).1 h (names_comp r s u v f)
  have j := guess_exact (affine r s u) (mul v s) X
  have q := NamedGraph.trans (ready (affine r s u) (mul v s) f).1 g ⟨j.2,j.1⟩
  intro a
  have m := FixedSorted.both (RealGrid.ready A).1 (RealGrid.ready B).1 q a
  exact ⟨(RealGrid.tests A a).1.symm.trans (m.1.trans (RealGrid.tests B a).1),
    (RealGrid.tests A a).2.symm.trans (m.2.trans (RealGrid.tests B a).2)⟩

private theorem mul_carry (x : Value) {s v : Value} (h : Same s v) :
    Same (mul x s) (mul x v) := by
  dsimp only [Same,mul] at h ⊢
  have p := congrArg (fun z : Int=>x.v*x.d*z) h
  simp only [timesComm,slide,switch] at p ⊢
  exact p

theorem parameters {r s u v : Value} (h : Same r u) (j : Same s v)
    (X : Point) : CutHost.Same (point r s X) (point u v X) := by
  have f := RealGrid.ready X
  have p := ready r s f
  have q := ready u v f
  have g : Agree (graph r s (guess X)) (graph u v (guess X)) := by
    apply (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    apply JoinAudit.exact_enough p.1 q.1 p.2 q.2
    intro n
    obtain ⟨x,e⟩ := f.1 n
    exact ⟨_,_,late.mpr ⟨x,e,rfl⟩,late.mpr ⟨x,e,rfl⟩,GaugeReplay.carryAdd h (mul_carry x j)⟩
  exact FixedSorted.both p.1 q.1 g

theorem arbitrary_zero (r s : Value) (X : Point) (h : s.v=0) :
    CutHost.Same (point r s X) (CutHost.rat r) := by
  have e : Same s (MovingWindow.atom 0) := by
    dsimp only [Same,MovingWindow.atom]
    rw [h,zeroTimes,zeroTimes]
  intro a
  exact ⟨((parameters rfl e X a).1).trans (RepresentedAffinePoint.collapse r X a).1,
    ((parameters rfl e X a).2).trans (RepresentedAffinePoint.collapse r X a).2⟩

theorem arbitrary_zero_integral {a b : Value} (r s C : Value) (cs : List Value)
    (ab : CutAudit.lt a b) {X Y : Point}
    (x : ClosureTag.Inside a b X) (y : ClosureTag.Inside a b Y) (h : s.v=0) :
    Agree (IntrinsicDirectedAnchor.intrinsic
      (PolynomialPrimitiveBuilder.graph (PolynomialAffineDiagonal.integrand r s cs)) x y)
      (NamedGraph.constant (MovingWindow.atom 0)) := by
  let ds := PolynomialAffineCompiler.compile r s cs
  let F := IntrinsicDirectedAnchor.intrinsic (PolynomialPrimitiveBuilder.graph ds) x y
  have l : Ready F := IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left a)
    (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left a) _)
    (PolynomialPrimitiveBuilder.integrable C ds ab) x y
  have q : ∀ z : Value, Same (mul z s) (MovingWindow.atom 0) := by
    intro z
    dsimp only [Same,mul,MovingWindow.atom]
    rw [h,Int.mul_zero,zeroTimes,zeroTimes]
  have Z : Agree (PolynomialIntegralScalar.mapped s F) (NamedGraph.constant (MovingWindow.atom 0)) := by
    have finish {k : Int} (hk : 0<k)
        (e : RelationalTail.Sep k (MovingWindow.atom 0) (MovingWindow.atom 0)) : False :=
      SignedOrderCore.noLt (SignedOrderCore.refl _) (RelationalTail.pos hk e)
    constructor
    · intro k hk
      refine ⟨0,?_⟩
      rintro z _ hz ⟨_,_,rfl⟩ e
      obtain ⟨u,_,rfl⟩ := PolynomialIntegralScalar.map_late.mp hz
      exact finish hk (GaugeReplay.carrySep rfl (q u) e)
    · intro k hk
      refine ⟨0,?_⟩
      rintro _ z ⟨_,_,rfl⟩ hz e
      obtain ⟨u,_,rfl⟩ := PolynomialIntegralScalar.map_late.mp hz
      exact finish hk (GaugeReplay.carrySep (q u) rfl e)
  exact NamedGraph.trans (PolynomialIntegralScalar.map_ready s l).1
    (DirectedPolynomialLinearity.scale_all s C ds ab x y) Z

#print axioms arbitrary_zero_integral
#print axioms parameters
#print axioms arbitrary_zero
#print axioms rational_comp
#print axioms names_comp
#print axioms points_comp
end RepresentedAffineComposition
