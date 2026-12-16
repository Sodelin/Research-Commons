import NonlinearTaggedPush0305
import QuadraticChange0305
import QuotientMeshResult
set_option autoImplicit false
namespace CoefficientPole.UniformNonlinearPush0305
open ModulusZone (Value)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open GaugeReplay (carryLe)
open OptionalTailBudget (AbsAtMost)
open FreeSeam (Block)
open FiniteIntervalBounds (Bounded)
open NonlinearTaggedPush0305 (pull Exact)
open MonotoneMeshImage0305 (Monotone FineMap)

private theorem brackets {u v W : Value} (A : AbsAtMost W (add u (neg v))) :
    le u (add v W) ∧ le v (add u W) := by
  have L : Same (add v (add u (neg v))) u := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have R : Same (add u (neg (add u (neg v)))) v := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.neg_add,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact ⟨carryLe L rfl (Spike.Stack.monotone v A.1),carryLe R rfl (Spike.Stack.monotone u A.2)⟩

/-- For requested target mesh precision and comparison tolerance, choose
    one source cutoff independent of the mesh, tags, or endpoints. -/
theorem push {P D : Value → Value} {S : Value → Value → Value} {G : Value → Value → Value → Prop}
    {a b : Value} (Mono : Monotone P a b) (C : Exact P S)
    (F : ∀ j : Int, 0<j → ∃ i : Int, 0<i ∧ FineMap P a b i j)
    (B : ∀ e : Int, 0<e → ∃ i : Int, 0<i ∧ ∀ p x y t z, InWindow p a b →
      InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → G p (P t) z →
        Near e (RealLinear.mul z (D t)) (RealLinear.mul z (S x y)))
    {j t : Int} (J : 0<j) (T : 0<t) :
    ∃ i : Int, 0<i ∧ ∀ k, i≤k → ∀ p u v w, InWindow p a b →
      InWindow u a b → InWindow v a b → Block (pull P D (G p)) a b k u v w →
        ∃ z, Block (G p) (P a) (P b) j (P u) (P v) z ∧ Near t w z := by
  obtain ⟨d,DP,Bounds⟩ := CubicTiltFTC.major a b
  let e := t*(d+d)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt T) (Int.add_nonneg (Int.le_of_lt DP) (Int.le_of_lt DP))) (by decide)
  obtain ⟨i,I,FM⟩ := F j J
  obtain ⟨b',BP,MB⟩ := B e E
  refine ⟨max i b',Int.lt_of_lt_of_le I (Int.le_max_left ..),fun k K p u v w P0 U V W => ?_⟩
  have IK := Int.le_trans (Int.le_max_left i b') K
  have BK := Int.le_trans (Int.le_max_right i b') K
  obtain ⟨z,Z,A⟩ := NonlinearTaggedPush0305.pushBlock (Int.lt_of_lt_of_le I IK) J E Mono C
    (fun x y X Y H => FM x y X Y (FiniteModulusSum.monotone I IK H))
    (fun x y t z X Y Z H L G => MB p x y t z P0 X Y Z
      (FiniteModulusSum.monotone BP BK H) (FiniteModulusSum.monotone BP BK L) G) U V W
  have Big := PacketMeshExact.width_budget T (Bounds u U) (Bounds v V)
  obtain ⟨A1,A2⟩ := brackets A
  exact ⟨z,Z,⟨GaugeLedger.small T E Big A2,GaugeLedger.small T E Big A1⟩⟩

private theorem comm (x y : Value) : RealLinear.mul x y=RealLinear.mul y x := by
  have E {a b : Value} (v : a.v=b.v) (d : a.d=b.d) : a=b := by
    cases a; cases b; cases v; cases d; rfl
  exact E (Int.mul_comm ..) (Int.mul_comm ..)

open QuadraticChange0305 (change secant jacobian)

/-- Checked instance for a genuine quadratic change, with a bounded
    target integrand and monotonicity isolated as an explicit premise. -/
theorem quadratic (r s c a b : Value) (G : Value → Value → Value → Prop) {A : Int}
    (AP : 0<A) (Bound : ∀ p t z, InWindow p a b → InWindow t a b → G p (change r s c t) z → Bounded A z)
    (Mono : Monotone (change r s c) a b) {j t : Int} (J : 0<j) (T : 0<t) :
    ∃ i : Int, 0<i ∧ ∀ k, i≤k → ∀ p u v w, InWindow p a b → InWindow u a b → InWindow v a b →
      Block (pull (change r s c) (jacobian s c) (G p)) a b k u v w →
        ∃ z, Block (G p) (change r s c a) (change r s c b) j (change r s c u) (change r s c v) z ∧ Near t w z := by
  apply push Mono (QuadraticChange0305.exact r s c) _ _ J T
  · intro j J
    obtain ⟨L,LP,F⟩ := QuadraticChange0305.windowLip r s c a b
    exact ⟨j*L,Int.mul_pos J LP,F j J⟩
  · intro e E
    obtain ⟨DP,C⟩ := FiniteScalarModulus.major_bounds c
    refine ⟨(2*(e*A))*FiniteScalarModulus.major c,
      Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos E AP)) DP,fun p x y t z P0 X Y T HX HY Gt => ?_⟩
    rw [comm z (jacobian s c t),comm z (secant s c x y)]
    have R := QuadraticChange0305.nearJacobian (s:=s) C (Int.mul_pos E AP) HX HY
    exact RateContinuity.pull E (RealLinear.slope ..) (Bound p t z P0 T Gt) ⟨R.2,R.1⟩

#print axioms push
#print axioms quadratic
end CoefficientPole.UniformNonlinearPush0305
