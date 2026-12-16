import TernaryRationalCell0220
import CompletedAffineMeshScaleRecode0300
set_option autoImplicit false
namespace CoefficientPole.RealTagAudit0420
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree constant)
open MetricChart (Close)
open MovingWindow (Near atom)
open OptionalTailBudget (AbsAtMost)
open GaugeLedger (unit)
open WindowSlope (le area)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryAdd carryLe carryArea)
open SymbolicResidual0015 (disp)
open CubicTiltFTC (prod)
local notation "M" => RealLinear.mul

/-- A local score reads one independently realized ordinate, and carries
    an exact rational certificate for the same cell's weighted product. -/
def score (a b : Value) (F : Family) : Family := fun n w =>
  ∃ x, Late F n x ∧ Same w (area a b x)

theorem scoreLate {a b : Value} {F : Family} {n : Nat} {w : Value} :
    Late (score a b F) n w ↔ ∃ x, Late F n x ∧ Same w (area a b x) := by
  constructor
  · rintro ⟨i,I,x,X,W⟩
    exact ⟨x,lower_cutoff I X,W⟩
  · rintro ⟨x,X,W⟩
    exact ⟨n,Nat.le_refl _,x,X,W⟩

theorem supply (a b : Value) {F : Family} (S : Supply F) :
    Supply (score a b F) := by
  intro n
  obtain ⟨x,X⟩ := S n
  exact ⟨area a b x,scoreLate.mpr ⟨x,X,rfl⟩⟩

private theorem negSame {u v : Value} (E : Same u v) : Same (neg u) (neg v) := by
  simpa only [Same,neg,Int.neg_mul] using congrArg (fun r : Int => -r) E

private theorem nearAbs {j : Int} (J : 0<j) {x y : Value} (H : Near j x y) :
    AbsAtMost (unit J) (add x (neg y)) := by
  obtain ⟨L,R⟩ := H
  have A := Int.le_of_lt (Int.lt_of_not_ge L)
  have B := Int.le_of_lt (Int.lt_of_not_ge R)
  constructor
  · change (x.v*y.d+(-y.v)*x.d)*j ≤ 1*(x.d*y.d)
    rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul,Int.mul_comm]
    simpa only [Int.mul_comm] using B
  · change -(x.v*y.d+(-y.v)*x.d)*j ≤ 1*(x.d*y.d)
    rw [show (-y.v)*x.d= -(y.v*x.d) from Int.neg_mul ..,←Int.sub_eq_add_neg,Int.neg_sub,Int.one_mul,Int.mul_comm]
    exact A

private theorem mulMono {d x y : Value} (D : 0≤d.v) (E : le x y) :
    le (M d x) (M d y) := by
  change x.v*y.d≤y.v*x.d at E
  change (d.v*x.v)*(d.d*y.d) ≤ (d.v*y.v)*(d.d*x.d)
  have T := Int.mul_le_mul_of_nonneg_left E (Int.mul_nonneg D (SignedOrderCore.weak d.pos))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using T

private theorem areaMono {a b x y : Value} (AB : le a b) (H : le x y) :
    le (area a b x) (area a b y) := by
  change a.v*b.d≤b.v*a.d at AB
  have D : 0≤(disp a b).v := by
    change 0≤b.v*a.d+(-a.v)*b.d
    rw [Int.neg_mul]
    omega
  rw [TernarySecantControl0215.areaEq,TernarySecantControl0215.areaEq]
  exact mulMono D H

private theorem areaNeg (a b x : Value) : Same (area a b (neg x)) (neg (area a b x)) := by
  simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]

/-- A local width-weighted estimate valid even at width zero. No division,
    positive separation or computational rational normalization is used. -/
theorem rationalError {a b x y u v : Value} {j : Int} (J : 0<j)
    (AB : le a b) (N : Near j x y) (U : Same u (area a b x)) (V : Same v (area a b y)) :
    AbsAtMost (area a b (unit J)) (add u (neg v)) := by
  have E := same_trans (carryAdd U (negSame V))
    (same_trans (carryAdd rfl (areaNeg a b y).symm) (GaugeLedger.linear a b x (neg y)).symm)
  obtain ⟨L,R⟩ := nearAbs J N
  exact ⟨carryLe E.symm rfl (areaMono AB L),
    carryLe (same_trans (areaNeg a b (add x (neg y))) (negSame E).symm) rfl (areaMono AB R)⟩

/-- Crucial quantifier order: fix a requested accuracy, then pick one
    ordinate cutoff, valid across all rational cells and arbitrary
    independent exact encodings of their score readouts. -/
theorem widthError {F G : Family} (E : Agree F G) {j : Int} (J : 0<j) :
    ∃ d : Nat, ∀ a b, le a b → ∀ u v,
      Late (score a b F) d u → Late (score a b G) d v →
      AbsAtMost (area a b (unit J)) (add u (neg v)) := by
  obtain ⟨d,D⟩ := NamedContinuity.close_of_agree E J
  refine ⟨d,fun a b AB u v U V => ?_⟩
  obtain ⟨x,X,P⟩ := scoreLate.mp U
  obtain ⟨y,Y,Q⟩ := scoreLate.mp V
  exact rationalError J AB (D x y X Y) P Q

theorem scaleAgree (a b : Value) {F : Family} (S : Supply F) (C : Cauchy F) :
    Agree (CompletedAffineMeshScale0300.scale (disp a b) F) (score a b F) := by
  have R := (CompletedAffineMeshScale0300.complete (disp a b) S C)
  have Q := CompletedAffineMeshScaleRecode0300.fromDelayedUnscaled R.1 R.2 (F:=score a b F) (G:=CompletedAffineMeshScale0300.scale (disp a b) F) (fun n => ⟨n,fun w W => ?_⟩)
  · exact ⟨Q.2.2,Q.2.1⟩
  obtain ⟨v,V,E⟩ := scoreLate.mp W
  exact ⟨M (disp a b) v,CompletedAffineMeshScale0300.scaleLate.mpr ⟨v,V,rfl⟩,
    same_trans E (by rw [TernarySecantControl0215.areaEq]; exact rfl)⟩

/-- Completed cell scores agree exactly, even when either side picks
    separately scaled rational representatives of the ordinates. -/
theorem agrees (a b : Value) {F G : Family} (SF : Supply F) (SG : Supply G)
    (CF : Cauchy F) (CG : Cauchy G) (A : Agree F G) :
    Agree (score a b F) (score a b G) := by
  have U := scaleAgree a b SF CF
  have V := scaleAgree a b SG CG
  have R := CompletedAffineMeshScaleRecode0300.congr (disp a b) SF SG CF CG A
  exact NamedGraph.trans (CompletedAffineMeshScale0300.complete (disp a b) SF CF).1 ⟨U.2,U.1⟩
    (NamedGraph.trans (CompletedAffineMeshScale0300.complete (disp a b) SG CG).1 R V)

#print axioms rationalError
#print axioms widthError
#print axioms agrees
end CoefficientPole.RealTagAudit0420

