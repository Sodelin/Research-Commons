import DoubleRootAudit2240
import AffineRootPanel2240
set_option autoImplicit false
namespace CoefficientPole.DoubleRootCompleted2245
open ModulusZone (Value)
open MasonGuardRational (read)
open BernsteinRawQuadratic (row)
open RawQuadraticVertex2210 (vertex)
open RelationalTail (Family Sep)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open NamedRootUniquenessInterface2225 (RootAt)
open WindowSlope (le)
open MovingWindow (atom Near)

def budget (q z k : Int) := (k*k)*(4*(q.natAbs:Int)*z)

private theorem cross_sq (l q : Int) (G : q≠0) (x : Value) :
    let v := vertex l q G
    (x.v*v.d-v.v*x.d)*(x.v*v.d-v.v*x.d) =
      (2*q*x.v+l*x.d)*(2*q*x.v+l*x.d) := by
  by_cases Q : 0<q
  · simp only [vertex,dif_pos Q,Int.neg_mul,Int.sub_eq_add_neg,Int.neg_neg]
    rw [Int.mul_comm x.v (2*q)]
  · simp only [vertex,dif_neg Q,Int.mul_neg]
    have A : x.v*(2*q)=2*q*x.v := Int.mul_comm ..
    rw [A,show -(2*q*x.v)-l*x.d = -(2*q*x.v+l*x.d) by rw [Int.neg_add,Int.sub_eq_add_neg],
      Int.neg_mul,Int.mul_neg,Int.neg_neg]

theorem away_of_sep (c l q z : Int) (G : q≠0) (Z : 0<z) (D : l*l=4*q*c)
    (x : Value) (k : Int)
    (S : Sep k (vertex l q G) x ∨ Sep k x (vertex l q G)) :
    RationalProgram.Away (budget q z k) (read (row c l q z Z) x) := by
  let v := vertex l q G
  let e := x.v*v.d-v.v*x.d
  let C := BernsteinWindow.quad c l q x.d x.v
  have F : e*e=(4*q)*C := (cross_sq l q G x).trans (DoubleRootAudit2240.square_factor c l q x.v x.d D)
  have h : x.d*x.d ≤ (k*k)*(e*e) := by
    have J : x.d ≤ v.d*x.d := by
      simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right (show 1≤v.d from v.pos) (Int.le_of_lt x.pos)
    rcases S with S|S
    · change v.d*x.d ≤ k*e at S
      have S' := Int.le_trans J S
      have T := Int.mul_le_mul S' S' (Int.le_of_lt x.pos) (Int.le_of_lt (Int.lt_of_lt_of_le x.pos S'))
      rwa [show k*e*(k*e)=(k*k)*(e*e) by ac_rfl] at T
    · change x.d*v.d ≤ k*(v.v*x.d-x.v*v.d) at S
      rw [Int.mul_comm x.d v.d,show v.v*x.d-x.v*v.d = -e by dsimp [e]; omega] at S
      have S' := Int.le_trans J S
      have T := Int.mul_le_mul S' S' (Int.le_of_lt x.pos) (Int.le_of_lt (Int.lt_of_lt_of_le x.pos S'))
      rwa [show k*(-e)*(k*(-e))=(k*k)*(e*e) by simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg]; ac_rfl] at T
  have Y := QuadraticSlope2225.read_fields c l q z Z x.d x.v x.pos
  have YY : QuadraticSlope2225.location x.d x.pos x.v = x := by cases x; rfl
  rw [YY] at Y
  have J := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos Z (Int.mul_pos Z x.pos)))
  rw [F] at J
  let m := (q.natAbs:Int)
  have MQ : q=m ∨ q= -m := Int.natAbs_eq q
  unfold RationalProgram.Away
  rw [Y.1,Y.2]
  rcases MQ with M|M
  · rw [M] at J
    exact Or.inl (by unfold budget; dsimp only [m] at J; change _ ≤ _* (z*(x.d*C)); simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using J)
  · rw [M,Int.mul_neg,Int.neg_mul,Int.mul_neg,Int.neg_mul] at J
    exact Or.inr (by unfold budget; dsimp only [m] at J; change _ ≤ _* (-(z*(x.d*C))); simpa only [Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using J)


theorem allRoots (c l q z : Int) (G : q≠0) (Z : 0<z) (D : l*l=4*q*c)
    (a b : Value) (AB : le a b) (X : Family) (H : RootAt (row c l q z Z) a b X) :
    Agree X (constant (vertex l q G)) := by
  let v := vertex l q G
  have A (k : Int) (K : 0<k) : MetricChart.Close k X (constant v) := by
    have KK : 0<2*k := Int.mul_pos (by decide) K
    let m := budget q z (2*k)
    have M : 0<m := Int.mul_pos (Int.mul_pos KK KK)
      (Int.mul_pos (Int.mul_pos (by decide) (Int.ofNat_lt.mpr (Int.natAbs_pos.mpr G))) Z)
    obtain ⟨i,I⟩ := NamedContinuity.close_of_agree H.2 M
    obtain ⟨x,L,R,C,E⟩ := NamedContinuity.both AB H.1 KK (SignedOrderCore.positive i)
    have N := I (read (row c l q z Z) x) (atom 0)
      ⟨i,Nat.le_refl _,x,⟨L,R⟩,E,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩
    have T : ¬ (Sep (2*k) v x ∨ Sep (2*k) x v) := by
      intro S
      have F := away_of_sep c l q z G Z D x (2*k) S
      exact ((BernsteinLocalMargin2140.zeroSep m _).mpr F).elim N.2 N.1
    obtain ⟨n,F⟩ := C
    refine ⟨n,?_⟩
    rintro y w Y ⟨_,_,rfl⟩
    have J := F y x Y ⟨n,Nat.le_refl _,rfl⟩
    exact ⟨fun S => (RelationalTail.split S x).elim J.1 (fun P => T (.inr P)),
      fun S => (RelationalTail.split S x).elim (fun P => T (.inl P)) J.2⟩
  constructor
  · intro k K
    obtain ⟨n,N⟩ := A k K
    exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · intro k K
    obtain ⟨n,N⟩ := A k K
    exact ⟨n,fun x y X Y => (N y x Y X).1⟩

theorem iffInside (c l q z : Int) (G : q≠0) (Z : 0<z) (D : l*l=4*q*c)
    (a b : Value) (AB : le a b) :
    PolynomialDecisionNamed2200.NamedRoot (row c l q z Z) a b ↔ PoleFixture.In a b (vertex l q G) := by
  constructor
  · rintro ⟨X,C,A⟩
    exact QuadraticIrrationalAudit2230.rational_agree_in C (allRoots c l q z G Z D a b AB X ⟨C,A⟩)
  · intro I
    exact ⟨_,DoubleRootAudit2240.double_root_present _ a b c l q rfl G D I⟩

theorem unique (c l q z : Int) (G : q≠0) (Z : 0<z) (D : l*l=4*q*c)
    (a b : Value) (AB : le a b) :
    NamedRootUniquenessInterface2225.Unique (row c l q z Z) a b := by
  intro X Y A B
  have L := allRoots c l q z G Z D a b AB X A
  have R := allRoots c l q z G Z D a b AB Y B
  have T : RelationalTail.Supply (constant (vertex l q G)) := fun n => ⟨_,n,Nat.le_refl _,rfl⟩
  exact NamedGraph.trans T L ⟨R.2,R.1⟩

#print axioms away_of_sep
#print axioms allRoots
#print axioms iffInside
#print axioms unique
end CoefficientPole.DoubleRootCompleted2245
