import SecantControlIntegral1810
set_option autoImplicit false
namespace SignedControlIntegral
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same same_trans)
open WindowSlope (le)
open CutAudit (lt)
open OrientedCut (neg involution)
open MovingWindow (atom)
open RealLinear (mul)
open PolynomialWidth (Pull)
open CutHost (Point)
open ClosureTag (Inside)
open IntrinsicDirectedAnchor (intrinsic)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
open SignedOrderCore PairArithmetic
open SecantProduct (Control)

private theorem mul_sign (u : Value) : mul u (atom (-1))=neg u := by
  have ext {p q : Value} (v : p.v=q.v) (d : p.d=q.d) : p=q := by
    cases p;cases q;dsimp only at v d;cases v;cases d;rfl
  apply ext
  · change u.v*(-1)= -u.v
    rw [timesNeg,timesComm u.v 1,Int.one_mul]
  · change u.d*1=u.d
    rw [timesComm,Int.one_mul]

private theorem double_sign (u v : Value) : mul (neg u) (neg v)=mul u v := by
  have ext {p q : Value} (v : p.v=q.v) (d : p.d=q.d) : p=q := by
    cases p;cases q;dsimp only at v d;cases v;cases d;rfl
  apply ext
  · change (-u.v)*(-v.v)=u.v*v.v
    rw [timesNeg,timesComm (-u.v) v.v,timesNeg,Int.neg_neg,timesComm]
  · rfl

theorem same_tag (f d : Value→Value) (G : Graph) (t v : Value) :
    Pull f d G t v ↔ Pull (fun x=>neg (f x)) (fun x=>neg (d x)) (ReflectedIntegral.graph G) t v := by
  constructor
  · rintro ⟨z,u,h,e,w⟩
    refine ⟨neg z,neg u,⟨u,z,h,?_,?_⟩,WindowPacket.neg_same e,?_⟩
    · rw [ReflectedIntegral.rational,involution];rfl
    · rw [mul_sign];rfl
    · rw [double_sign];exact w
  · rintro ⟨z,u,⟨v0,z0,h,e,w⟩,k,fv⟩
    rw [ReflectedIntegral.rational] at e
    rw [mul_sign] at w
    have hi := WindowPacket.neg_same k
    rw [involution] at hi
    have p := CubicTiltFTC.prod (show Same (neg (d t)) (neg (d t)) from rfl) w
    rw [double_sign] at p
    exact ⟨z0,v0,h,same_trans hi e.symm,same_trans fv p⟩

private theorem reflect_integrates {f : Value→Value} {G : Graph} {a b : Value}
    (g : Integrates G (f b) (f a)) :
    Integrates (ReflectedIntegral.graph G) (neg (f a)) (neg (f b)) := by
  apply ReflectedIntegral.integrates
  rw [involution,involution]
  exact g

theorem budget {f d : Value→Value} {S : Value→Value→Value} {a b : Value} {M C : Int}
    (ch : DecreasingCofinalChart.Chart f a b) (T : Control f S d a b M C) {G : Graph}
    (g : Integrates G (f b) (f a)) :
    MonotoneMeshBudget.Cofinal (fun x=>neg (f x)) (Pull f d G) (ReflectedIntegral.graph G) a b := by
  have Q := SecantControlIntegral.automatic_budget (AntiMonotoneSharp.reflect_output T)
    (CofinalChartIntegral.geometry (DecreasingCofinalChart.increasing ch)) (reflect_integrates g)
  intro m hm
  obtain ⟨n,hn,N⟩ := Q m hm
  exact ⟨n,hn,fun x y t v a b xy fine xt ty p=>N x y t v a b xy fine xt ty ((same_tag f d G t v).mp p)⟩

theorem integrable {f d : Value→Value} {S : Value→Value→Value} {a b : Value} {M C : Int}
    (ch : DecreasingCofinalChart.Chart f a b) (T : Control f S d a b M C) (ab : lt a b) {G : Graph}
    (g : Integrates G (f b) (f a)) (s : Dense (Pull f d G) a b) : Integrates (Pull f d G) a b :=
  (CofinalMeshBudget.recover (CofinalChartIntegral.geometry (DecreasingCofinalChart.increasing ch))
    (budget ch T g) ab (OrdinaryTag.supply.mpr ⟨ab,s⟩) (reflect_integrates g)).1

theorem rooted {f d : Value→Value} {S : Value→Value→Value} {a b : Value} {M C : Int}
    (ch : DecreasingCofinalChart.Chart f a b) (T : Control f S d a b M C) (ab : lt a b) {G : Graph}
    (g : Integrates G (f b) (f a)) (s : Dense (Pull f d G) a b) {U V : Point}
    (u : Inside (f b) (f a) U) (v : Inside (f b) (f a) V) :
    Agree (intrinsic (Pull f d G) (DecreasingCofinalChart.inverse_inside ch u) (DecreasingCofinalChart.inverse_inside ch v))
      (intrinsic G u v) :=
  DecreasingIntegral.rooted ch ab (budget ch T g) (OrdinaryTag.supply.mpr ⟨ab,s⟩) g u v

#print axioms same_tag
#print axioms budget
#print axioms integrable
#print axioms rooted
end SignedControlIntegral

