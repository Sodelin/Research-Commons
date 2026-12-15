import IntrinsicPolynomialSubstitution
import RepresentedAffineComposition1525
set_option autoImplicit false
namespace AffinePullbackComposition
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open PolynomialAffineCompiler (affine compile exact_eval)
open PolynomialAffineDiagonal (integrand pull_eval)
open FiniteHornerModulus (eval)
open PolynomialPrimitiveBuilder (graph)
open IntrinsicDirectedAnchor (intrinsic)
open ClosureTag (Inside)
open CutHost (Point)
open NamedGraph (Agree)
open RelationalTail (Family)
open CalibrationCharacterization (Ready)
open CutAudit (lt)
variable {a b : Value}

def shift (r s u : Value) := affine r s u
def scale (s v : Value) := mul v s

theorem input (r s u v x : Value) :
    Same (affine r s (affine u v x)) (affine (shift r s u) (scale s v) x) := by
  dsimp only [Same,affine,shift,scale,add,mul,AdjacentSplice.plus]
  conv =>
    lhs
    simp only [timesComm,slide,switch,distribute,distributeLeft,asc]
  conv =>
    rhs
    simp only [timesComm,slide,switch,distribute,distributeLeft,asc]

theorem compile_semantics (r s u v x : Value) (cs : List Value) :
    Same (eval x (compile u v (compile r s cs))) (eval x (compile (shift r s u) (scale s v) cs)) :=
  same_trans (exact_eval u v x _)
    (same_trans (exact_eval r s (affine u v x) cs)
      (same_trans (HornerPacket.eval_same cs (input r s u v x)) (exact_eval _ _ x cs).symm))

private theorem mul_assoc (a b c : Value) : mul (mul a b) c = mul a (mul b c) := by
  dsimp only [mul]
  congr 1 <;> exact slide _ _ _

private theorem mul_comm (a b : Value) : mul a b = mul b a := by
  dsimp only [mul]
  congr 1 <;> exact timesComm _ _

theorem integrand_semantics (r s u v x : Value) (cs : List Value) :
    Same (eval x (integrand u v (integrand r s cs)))
      (eval x (integrand (shift r s u) (scale s v) cs)) := by
  have p := pull_eval u v x (integrand r s cs)
  have q := QuadraticTiltFTC.cm (pull_eval r s (affine u v x) cs) v
  rw [mul_assoc, mul_comm s v] at q
  have w := QuadraticTiltFTC.cm (HornerPacket.eval_same cs (input r s u v x)) (mul v s)
  exact same_trans p (same_trans q (same_trans w (pull_eval _ _ x cs).symm))

theorem accepted_ordinates (r s u v x w : Value) (cs : List Value) :
    graph (integrand u v (integrand r s cs)) x w ↔
      graph (integrand (shift r s u) (scale s v) cs) x w := by
  have h := integrand_semantics r s u v x cs
  exact ⟨fun e=>same_trans h.symm e,fun e=>same_trans h e⟩

theorem directed_integrals (r s u v C : Value) (cs : List Value) (ab : lt a b)
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (graph (integrand u v (integrand r s cs))) x y)
      (intrinsic (graph (integrand (shift r s u) (scale s v) cs)) x y) :=
  IntrinsicWindowTransport.grow (refl _) (refl _)
    (fun x w _ _ h=>(accepted_ordinates r s u v x w cs).mp h)
    (PolynomialPrimitiveBuilder.integrable C (integrand u v (integrand r s cs)) ab)
    (PolynomialPrimitiveBuilder.integrable C (integrand (shift r s u) (scale s v) cs) ab) x y

theorem name_images (r s u v : Value) {F : Family} (f : Ready F) :
    Agree (RepresentedAffinePoint.graph r s (RepresentedAffinePoint.graph u v F))
      (RepresentedAffinePoint.graph (shift r s u) (scale s v) F) := by
  have p := RepresentedAffinePoint.ready r s (RepresentedAffinePoint.ready u v f)
  have q := RepresentedAffinePoint.ready (shift r s u) (scale s v) f
  apply (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
  apply JoinAudit.exact_enough p.1 q.1 p.2 q.2
  intro n
  obtain ⟨x,h⟩ := f.1 n
  exact ⟨_,_,RepresentedAffinePoint.late.mpr ⟨_,RepresentedAffinePoint.late.mpr ⟨x,h,rfl⟩,rfl⟩,
    RepresentedAffinePoint.late.mpr ⟨x,h,rfl⟩,input r s u v x⟩

theorem points (r s u v : Value) (X : Point) :
    CutHost.Same (RepresentedAffinePoint.point r s (RepresentedAffinePoint.point u v X))
      (RepresentedAffinePoint.point (shift r s u) (scale s v) X) := by
  let Y := RepresentedAffinePoint.point u v X
  let A := RepresentedAffinePoint.point r s Y
  let B := RepresentedAffinePoint.point (shift r s u) (scale s v) X
  have f := RealGrid.ready X
  have h := NamedGraph.trans (RepresentedAffinePoint.ready r s (RealGrid.ready Y)).1
    (RepresentedAffinePoint.guess_exact r s Y)
    (RepresentedAffinePoint.congr r s (RepresentedAffinePoint.guess_exact u v X))
  have g := NamedGraph.trans (RepresentedAffinePoint.ready r s (RepresentedAffinePoint.ready u v f)).1 h
    (name_images r s u v f)
  have j := RepresentedAffinePoint.guess_exact (shift r s u) (scale s v) X
  have q := NamedGraph.trans (RepresentedAffinePoint.ready (shift r s u) (scale s v) f).1 g ⟨j.2,j.1⟩
  intro a
  have m := FixedSorted.both (RealGrid.ready A).1 (RealGrid.ready B).1 q a
  exact ⟨(RealGrid.tests A a).1.symm.trans (m.1.trans (RealGrid.tests B a).1),
    (RealGrid.tests A a).2.symm.trans (m.2.trans (RealGrid.tests B a).2)⟩

#print axioms input
#print axioms compile_semantics
#print axioms integrand_semantics
#print axioms accepted_ordinates
#print axioms directed_integrals
#print axioms name_images
#print axioms points
end AffinePullbackComposition
