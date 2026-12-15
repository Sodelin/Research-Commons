import DecreasingCofinalChart1710
import IntrinsicAffinePull
set_option autoImplicit false
namespace ReflectedIntegral
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open ClosureTag (Inside)
open MovingWindow (atom)
open OrientedCut (neg involution reverse)
open CircleCover (reflect)
open PolynomialAffineCompiler (affine)
open OrdinaryFreeSeam (Integrates)
open IntrinsicDirectedAnchor (intrinsic)
open NamedGraph (Agree)
open SignedOrderCore PairArithmetic
open RealGrid (guess)
variable {a b : Value} {X : Point} {G : Graph}

def graph (G : Graph) : Graph := CanonicalAffinePull.pull (atom 0) (atom (-1)) G

theorem rational (x : Value) : affine (atom 0) (atom (-1)) x=neg x := by
  have ext {p q : Value} (v : p.v=q.v) (d : p.d=q.d) : p=q := by
    cases p; cases q; dsimp only at v d; cases v; cases d; rfl
  apply ext
  · change 0*(x.d*1)+(x.v*(-1))*1 = -x.v
    rw [zeroTimes,comm 0,Int.add_zero,timesComm (x.v*(-1)) 1,Int.one_mul,
      timesNeg,timesComm x.v 1,Int.one_mul]
  · change (1:Int)*(x.d*1) = x.d
    rw [Int.one_mul,timesComm x.d 1,Int.one_mul]

theorem reflected_point (X : Point) :
    CutHost.Same (RepresentedAffinePoint.point (atom 0) (atom (-1)) X) (reflect X) := by
  let F := RepresentedAffinePoint.graph (atom 0) (atom (-1)) (guess X)
  let H := reverse (guess X)
  have eq {n : Nat} {z : Value} : RelationalTail.Late F n z ↔ RelationalTail.Late H n z :=
    RepresentedAffinePoint.late.trans ⟨
      fun ⟨x,h,e⟩=>OrientedCut.late.mpr ⟨x,h,e.trans (rational x)⟩,
      fun h=>let ⟨x,g,e⟩:=OrientedCut.late.mp h; ⟨x,g,e.trans (rational x).symm⟩⟩
  have lo (t : Value) : RelationalTail.Lower F t ↔ RelationalTail.Lower H t :=
    ⟨fun ⟨j,h,n,k⟩=>⟨j,h,n,fun z q=>k z (eq.mpr q)⟩,
      fun ⟨j,h,n,k⟩=>⟨j,h,n,fun z q=>k z (eq.mp q)⟩⟩
  have up (t : Value) : RelationalTail.Upper F t ↔ RelationalTail.Upper H t :=
    ⟨fun ⟨j,h,n,k⟩=>⟨j,h,n,fun z q=>k z (eq.mpr q)⟩,
      fun ⟨j,h,n,k⟩=>⟨j,h,n,fun z q=>k z (eq.mp q)⟩⟩
  intro t
  change (RelationalTail.Lower F t ↔ X.U (neg t)) ∧
    (RelationalTail.Upper F t ↔ X.L (neg t))
  have N := involution t
  exact ⟨(lo t).trans ((N ▸ OrientedCut.lower (F:=guess X) (p:=neg t)).trans (RealGrid.tests X _).2),
    (up t).trans ((N ▸ OrientedCut.upper (F:=guess X) (p:=neg t)).trans (RealGrid.tests X _).1)⟩

theorem integrates (g : Integrates G (neg b) (neg a)) : Integrates (graph G) a b := by
  have h := g
  rw [←rational a,←rational b] at h
  exact (CanonicalAffinePull.integral_neg (r:=atom 0) (s:=atom (-1)) (by decide) h).1

private theorem intrinsic_cast {a b c d : Value} {X Y : Point}
    (p : a=c) (q : b=d) (x : Inside a b X) (y : Inside a b Y) :
    intrinsic G x y=intrinsic G (p ▸ q ▸ x) (p ▸ q ▸ y) := by
  cases p; cases q; rfl

theorem exact (g : Integrates G (neg b) (neg a)) (x : Inside a b X) {Y : Point} (y : Inside a b Y) :
    Agree (intrinsic (graph G) x y)
      (intrinsic G (DecreasingCofinalChart.reflect_inside x) (DecreasingCofinalChart.reflect_inside y)) := by
  have h := g
  rw [←rational a,←rational b] at h
  have p := IntrinsicAffinePull.negative (r:=atom 0) (s:=atom (-1)) (by decide) h x y
  have l := (AffineOrderIsomorphism.inside_neg (r:=atom 0) a b X (s:=atom (-1)) (by decide)).mpr x
  have u := (AffineOrderIsomorphism.inside_neg (r:=atom 0) a b Y (s:=atom (-1)) (by decide)).mpr y
  have q := IntrinsicEndpointAliases.exact g
    (rational a ▸ rational b ▸ l) (rational a ▸ rational b ▸ u)
    (DecreasingCofinalChart.reflect_inside x) (DecreasingCofinalChart.reflect_inside y)
    (reflected_point X) (reflected_point Y)
  have R := IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left (neg b))
    (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left (neg b)) (atom 0)) g
    (rational a ▸ rational b ▸ l) (rational a ▸ rational b ▸ u)
  have p' : Agree (intrinsic (graph G) x y)
      (intrinsic G (rational a ▸ rational b ▸ l) (rational a ▸ rational b ▸ u)) := by
    rw [←intrinsic_cast (rational b) (rational a) l u]
    exact p
  exact NamedGraph.trans R.1 p' q

#print axioms rational
#print axioms reflected_point
#print axioms integrates
#print axioms exact
end ReflectedIntegral
