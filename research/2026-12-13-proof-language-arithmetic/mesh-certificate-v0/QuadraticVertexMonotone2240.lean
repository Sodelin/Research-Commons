import QuadraticSlope2225
import RawQuadraticVertex2210
import NamedRootIsolation2225
set_option autoImplicit false
namespace CoefficientPole.QuadraticVertexMonotone2240
open ModulusZone (Value)
open MasonGuardRational (read)
open BernsteinRawQuadratic (row)
open RawQuadraticVertex2210 (vertex)
open WindowSlope (le)
open CutAudit (lt)
open QuadraticSlope2225 (location)

theorem station (l q : Int) (Q : q≠0) :
    l*(vertex l q Q).d+2*q*(vertex l q Q).v=0 := by
  unfold vertex
  split
  · change l*(2*q)+(2*q)*(-l)=0
    rw [Int.mul_neg,Int.mul_comm l (2*q)]
    omega
  · change l*(2*(-q))+(2*q)*l=0
    rw [Int.mul_neg,Int.mul_neg,Int.mul_comm l (2*q)]
    omega

private theorem slopeRight {l q : Int} (Q : 0<q) {x : Value}
    (H : le (vertex l q (by omega : q≠0)) x) : 0≤l*x.d+2*q*x.v := by
  let v := vertex l q (by omega : q≠0)
  have V := station l q (by omega : q≠0)
  have T := Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt (Int.mul_pos (show (0:Int)<2 by decide) Q))
  change (2*q)*(v.v*x.d) ≤ (2*q)*(x.v*v.d) at T
  have C := Int.mul_le_mul_of_nonneg_right (show 0≤l*v.d+2*q*v.v from by rw [V]; exact Int.le_refl _) (Int.le_of_lt x.pos)
  have E : (l*v.d+2*q*v.v)*x.d = (l*x.d)*v.d+(2*q)*(v.v*x.d) := by rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [E] at C
  apply Int.le_of_mul_le_mul_right _ v.pos
  rw [Int.zero_mul,Int.add_mul]
  have U : (2*q*x.v)*v.d = (2*q)*(x.v*v.d) := by ac_rfl
  rw [U]
  omega

private theorem slopeLeft {l q : Int} (Q : q<0) {x : Value}
    (H : le x (vertex l q (by omega : q≠0))) : 0≤l*x.d+2*q*x.v := by
  let v := vertex l q (by omega : q≠0)
  have V := station l q (by omega : q≠0)
  have T := Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt (Int.mul_pos (show (0:Int)<2 by decide) (Int.neg_pos_of_neg Q)))
  change (2*(-q))*(x.v*v.d) ≤ (2*(-q))*(v.v*x.d) at T
  rw [Int.mul_neg,Int.neg_mul,Int.neg_mul] at T
  have C := Int.mul_le_mul_of_nonneg_right (show 0≤l*v.d+2*q*v.v from by rw [V]; exact Int.le_refl _) (Int.le_of_lt x.pos)
  have E : (l*v.d+2*q*v.v)*x.d = (l*x.d)*v.d+(2*q)*(v.v*x.d) := by rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [E] at C
  apply Int.le_of_mul_le_mul_right _ v.pos
  rw [Int.zero_mul,Int.add_mul]
  have U : (2*q*x.v)*v.d = (2*q)*(x.v*v.d) := by ac_rfl
  rw [U]
  omega

theorem strictlyIncreasing (c l q z : Int) (Z : 0<z) (x y : Value) (O : lt x y)
    (H : (0<q ∧ 0≤l*x.d+2*q*x.v) ∨ (q<0 ∧ 0≤l*y.d+2*q*y.v)) :
    lt (read (row c l q z Z) x) (read (row c l q z Z) y) := by
  let d := x.d*y.d
  let D : 0<d := Int.mul_pos x.pos y.pos
  let u := x.v*y.d
  let v := y.v*x.d
  let x' := location d D u
  let y' := location d D v
  have X : AdjacentSplice.Same x' x := by change u*x.d=x.v*d; dsimp only [u,d]; ac_rfl
  have Y : AdjacentSplice.Same y' y := by change v*y.d=y.v*d; dsimp only [v,d]; ac_rfl
  have U : u<v := O
  have F : 0<l*d+q*(u+v) := by
    rcases H with ⟨Q,H⟩|⟨Q,H⟩
    · have A := Int.mul_nonneg H (Int.le_of_lt y.pos)
      have B := Int.mul_pos Q (show 0<v-u by omega)
      have E : l*d+q*(u+v)=(l*x.d+2*q*x.v)*y.d+q*(v-u) := by
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub]
        have E1 : l*d=l*x.d*y.d := by dsimp only [d]; ac_rfl
        have E2 : (2*q*x.v)*y.d=2*(q*u) := by dsimp only [u]; ac_rfl
        rw [E1,E2]
        omega
      rw [E]
      omega
    · have A := Int.mul_nonneg H (Int.le_of_lt x.pos)
      have B := Int.mul_pos (Int.neg_pos_of_neg Q) (show 0<v-u by omega)
      have E : l*d+q*(u+v)=(l*y.d+2*q*y.v)*x.d+(-q)*(v-u) := by
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.neg_mul]
        have E1 : l*d=l*y.d*x.d := by dsimp only [d]; ac_rfl
        have E2 : (2*q*y.v)*x.d=2*(q*v) := by dsimp only [v]; ac_rfl
        rw [E1,E2]
        omega
      rw [E]
      omega
  have Δ : 0<BernsteinWindow.quad c l q d v-BernsteinWindow.quad c l q d u := by
    rw [QuadraticSlope2225.delta]
    exact Int.mul_pos (by omega) F
  have P : lt (read (row c l q z Z) x') (read (row c l q z Z) y') := by
    unfold lt
    change (read (row c l q z Z) (location d D u)).v*(read (row c l q z Z) (location d D v)).d <
      (read (row c l q z Z) (location d D v)).v*(read (row c l q z Z) (location d D u)).d
    rw [(QuadraticSlope2225.read_fields c l q z Z d u D).1,(QuadraticSlope2225.read_fields c l q z Z d v D).1,
      (QuadraticSlope2225.read_fields c l q z Z d u D).2,(QuadraticSlope2225.read_fields c l q z Z d v D).2]
    exact Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_left
      (show BernsteinWindow.quad c l q d u < BernsteinWindow.quad c l q d v by omega) D) Z)
      (Int.mul_pos (Int.mul_pos Z Z) (Int.mul_pos (Int.mul_pos D D) D))
  apply Int.lt_of_not_ge
  intro R
  exact (Int.not_le.mpr P) (GaugeReplay.carryLe (MasonRootFiber.readInput _ Y).symm
    (MasonRootFiber.readInput _ X).symm R)

theorem convexRight (c l q z : Int) (Z : 0<z) (Q : 0<q) (x y : Value)
    (L : le (vertex l q (by omega : q≠0)) x) (O : lt x y) :
    lt (read (row c l q z Z) x) (read (row c l q z Z) y) :=
  strictlyIncreasing c l q z Z x y O (.inl ⟨Q,slopeRight Q L⟩)

theorem concaveLeft (c l q z : Int) (Z : 0<z) (Q : q<0) (x y : Value)
    (R : le y (vertex l q (by omega : q≠0))) (O : lt x y) :
    lt (read (row c l q z Z) x) (read (row c l q z Z) y) :=
  strictlyIncreasing c l q z Z x y O (.inr ⟨Q,slopeLeft Q R⟩)


theorem reflectedVertex (l q : Int) (Q : q≠0) :
    vertex (-l) (-q) (by omega) = vertex l q Q := by
  unfold vertex
  by_cases J : 0<q
  · rw [dif_pos J, dif_neg (show ¬0 < -q by omega)]
    simp only [Int.neg_neg]
  · rw [dif_neg J, dif_pos (show 0 < -q by omega)]
    simp only [Int.neg_neg]

theorem convexLeft (c l q z : Int) (Z : 0<z) (Q : 0<q) (x y : Value)
    (L : le y (vertex l q (by omega : q≠0))) (O : lt x y) :
    lt (read (row c l q z Z) y) (read (row c l q z Z) x) := by
  have L' : le y (vertex (-l) (-q) (by omega : -q≠0)) := by rwa [reflectedVertex l q (by omega)]
  have T := concaveLeft (-c) (-l) (-q) z Z (show -q<0 by omega) x y L' O
  change lt (read (RowSignReflection.reflected (row c l q z Z)) x)
    (read (RowSignReflection.reflected (row c l q z Z)) y) at T
  rw [RowSignReflection.read_eq,RowSignReflection.read_eq] at T
  unfold lt at T ⊢
  dsimp only [OrientedCut.neg] at T
  rw [Int.neg_mul,Int.neg_mul] at T
  omega

theorem concaveRight (c l q z : Int) (Z : 0<z) (Q : q<0) (x y : Value)
    (R : le (vertex l q (by omega : q≠0)) x) (O : lt x y) :
    lt (read (row c l q z Z) y) (read (row c l q z Z) x) := by
  have R' : le (vertex (-l) (-q) (by omega : -q≠0)) x := by rwa [reflectedVertex l q (by omega)]
  have T := convexRight (-c) (-l) (-q) z Z (show 0 < -q by omega) x y R' O
  change lt (read (RowSignReflection.reflected (row c l q z Z)) x)
    (read (RowSignReflection.reflected (row c l q z Z)) y) at T
  rw [RowSignReflection.read_eq,RowSignReflection.read_eq] at T
  unfold lt at T ⊢
  dsimp only [OrientedCut.neg] at T
  rw [Int.neg_mul,Int.neg_mul] at T
  omega


private theorem reflectZero (p : MasonGeneralRationalABC.Row) (a b : Value) (X : RelationalTail.Family)
    (H : NamedGraph.Agree (BernsteinLocalMargin2140.namedImage p a b X)
      (NamedGraph.constant (MovingWindow.atom 0))) :
    NamedGraph.Agree (BernsteinLocalMargin2140.namedImage (RowSignReflection.reflected p) a b X)
      (NamedGraph.constant (MovingWindow.atom 0)) := by
  constructor
  · intro k K
    obtain ⟨n,T⟩ := H.2 k K
    refine ⟨n,?_⟩
    rintro _ _ ⟨i,I,x,XI,C,rfl⟩ ⟨_,_,rfl⟩ S
    rw [RowSignReflection.read_eq] at S
    exact T _ _ ⟨n,Nat.le_refl _,rfl⟩ ⟨i,I,x,XI,C,rfl⟩ (OrientedCut.reflected.mp S)
  · intro k K
    obtain ⟨n,T⟩ := H.1 k K
    refine ⟨n,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨i,I,x,XI,C,rfl⟩ S
    rw [RowSignReflection.read_eq] at S
    exact T _ _ ⟨i,I,x,XI,C,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ (OrientedCut.reflected.mp S)

theorem strictDecreasingUnique (p : MasonGeneralRationalABC.Row) {a b : Value} (AB : le a b)
    (H : ∀ x y, PoleFixture.In a b x → PoleFixture.In a b y → lt x y →
      lt (read p y) (read p x))
    {X Y : RelationalTail.Family} (A : NamedContinuity.Center a b X) (B : NamedContinuity.Center a b Y)
    (ZA : NamedGraph.Agree (BernsteinLocalMargin2140.namedImage p a b X)
      (NamedGraph.constant (MovingWindow.atom 0)))
    (ZB : NamedGraph.Agree (BernsteinLocalMargin2140.namedImage p a b Y)
      (NamedGraph.constant (MovingWindow.atom 0))) : NamedGraph.Agree X Y := by
  apply NamedRootIsolation2225.strictCoincide (RowSignReflection.reflected p) AB _ A B
    (reflectZero p a b X ZA) (reflectZero p a b Y ZB)
  intro x y XI YI O
  have L := H x y XI YI O
  rw [RowSignReflection.read_eq,RowSignReflection.read_eq]
  unfold lt at L ⊢
  dsimp only [OrientedCut.neg]
  rw [Int.neg_mul,Int.neg_mul]
  omega

#print axioms strictDecreasingUnique
#print axioms convexLeft
#print axioms concaveRight
#print axioms strictlyIncreasing
#print axioms convexRight
#print axioms concaveLeft
end CoefficientPole.QuadraticVertexMonotone2240
