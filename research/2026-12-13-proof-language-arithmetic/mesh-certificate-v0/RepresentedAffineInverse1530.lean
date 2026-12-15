import RepresentedAffineComposition1525
import RationalReciprocal
import AffinePullbackComposition
set_option autoImplicit false
namespace RepresentedAffineInverse
open ModulusZone (Value)
open CutHost (Point)
open MovingWindow (atom)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (point graph ready guess_exact late)
open SignedOrderCore PairArithmetic

theorem exact_inverse (s : Value) (h : s.v≠0) :
    Same (mul s (RationalProgram.inv s)) (atom 1) := by
  apply RationalProgram.inv_exact s.pos
  have dmul {v : Int} (e : 1≤v) : s.d≤s.d*v := by
    have z := SignedOrderCore.scale s.pos e
    rw [timesComm s.d 1,Int.one_mul] at z
    exact z
  cases q : s.v with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h q)
    | succ n => exact .inl (dmul (q.symm ▸ (positive n : (1:Int)≤Int.ofNat (n+1))))
  | negSucc n =>
    apply Or.inr
    rw [q]
    exact dmul (positive n)

private theorem neutral_value (x : Value) : Same (affine (atom 0) (atom 1) x) x := by
  dsimp only [Same,affine,add,mul,AdjacentSplice.plus,atom]
  rw [zeroTimes,comm 0, Int.add_zero,timesComm x.v 1,Int.one_mul,
    timesComm x.d 1,Int.one_mul,Int.one_mul]
  exact congrArg (fun n : Int=>n*x.d) ((timesComm x.v 1).trans (Int.one_mul _))

theorem identity (X : Point) : CutHost.Same (point (atom 0) (atom 1) X) X := by
  have f := RealGrid.ready X
  have p := ready (atom 0) (atom 1) f
  have g := (RelationalTail.same_iff p.1 f.1 p.2 f.2).mpr
    (JoinAudit.exact_enough p.1 f.1 p.2 f.2 (by
      intro n
      obtain ⟨x,hx⟩ := f.1 n
      exact ⟨_,x,late.mpr ⟨x,hx,rfl⟩,hx,neutral_value x⟩))
  intro a
  have E := FixedSorted.both p.1 f.1 g a
  exact ⟨E.1.trans (RealGrid.tests X a).1,E.2.trans (RealGrid.tests X a).2⟩

private theorem cancel_zero (p : Value) : Same (add (neg p) p) (atom 0) := by
  dsimp only [Same,add,OrientedCut.neg,AdjacentSplice.plus,atom]
  rw [RationalProgram.nt,comm (-(p.v*p.d)),inverse,zeroTimes,zeroTimes]

def inversePoint (r s : Value) (X : Point) : Point :=
  point (neg (mul r (RationalProgram.inv s))) (RationalProgram.inv s) X

theorem recovers (r s : Value) (X : Point) (h : s.v≠0) :
    CutHost.Same (inversePoint r s (point r s X)) X := by
  let t := RationalProgram.inv s
  have e := AffinePullbackComposition.points (neg (mul r t)) t r s X
  have g := RepresentedAffineComposition.parameters (cancel_zero (mul r t)) (exact_inverse s h) X
  have u := identity X
  intro a
  exact ⟨(e a).1.trans ((g a).1.trans (u a).1),(e a).2.trans ((g a).2.trans (u a).2)⟩

private theorem offset_zero (r s t : Value) (h : Same (mul t s) (atom 1)) :
    Same (affine r s (neg (mul r t))) (atom 0) := by
  have T : t.v*s.v=t.d*s.d := by
    dsimp only [Same,mul,atom] at h
    rw [timesComm _ 1,Int.one_mul,Int.one_mul] at h
    exact h
  dsimp only [Same,affine,add,mul,OrientedCut.neg,AdjacentSplice.plus,atom]
  have c : -(r.v*t.v)*s.v = -(r.v*(t.d*s.d)) := by
    rw [RationalProgram.nt,slide,T]
  rw [c,slide r.d t.d s.d,RationalProgram.nt]
  have cross : r.v*(r.d*(t.d*s.d)) = r.v*(t.d*s.d)*r.d := by
    rw [slide,timesComm r.d (t.d*s.d)]
  rw [cross,inverse,zeroTimes,zeroTimes]

theorem on_to (r s : Value) (X : Point) (h : s.v≠0) :
    CutHost.Same (point r s (inversePoint r s X)) X := by
  let t := RationalProgram.inv s
  have k : Same (mul t s) (atom 1) := by
    have e := exact_inverse s h
    dsimp only [Same,mul,atom] at *
    rw [timesComm t.v s.v,timesComm t.d s.d]
    exact e
  have e := AffinePullbackComposition.points r s (neg (mul r t)) t X
  have g := RepresentedAffineComposition.parameters (offset_zero r s t k) k X
  have u := identity X
  intro a
  exact ⟨(e a).1.trans ((g a).1.trans (u a).1),(e a).2.trans ((g a).2.trans (u a).2)⟩

#print axioms on_to
#print axioms exact_inverse
#print axioms identity
#print axioms recovers
end RepresentedAffineInverse
