import LogRepresentedRational0345
import LogCofinalTarget0340
set_option autoImplicit false
namespace CoefficientPole.LogSeamCuts0345
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper)
open OrdinaryFreeSeam (Integrates)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point)
open PiecewiseMesh (pair)
open NamedGraph (Agree)
open MovingSeam (PlusCuts)
open CutAudit (lt)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open CalibrationCharacterization (Ready)
open AdjacentSplice (Same)

theorem ready {G : Graph} {a b : Value} {X Y : Point} (I : Integrates G a b)
    (X0 : Inside a b X) (Y0 : Inside a b Y) : Ready (intrinsic G X0 Y0) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) _) I X0 Y0

theorem plus {F D H : Family} (RF : Ready F) (RD : Ready D) (SH : Supply H)
    (E : Agree (pair F D) H) : PlusCuts F D H := by
  have P := PiecewiseMesh.supply.mpr ⟨RF.1,RD.1⟩
  have C := PiecewiseMesh.close RF.2 RD.2
  intro r
  have G := FixedSorted.both P SH E r
  have A := PiecewiseMesh.addition P C r
  exact ⟨G.1.symm.trans A.1,G.2.symm.trans A.2⟩

theorem seam {G : Graph} {a b : Value} {X Y Z : Point} (I : Integrates G a b)
    (X0 : Inside a b X) (Y0 : Inside a b Y) (Z0 : Inside a b Z) :
    PlusCuts (intrinsic G X0 Y0) (intrinsic G Y0 Z0) (intrinsic G X0 Z0) :=
  plus (ready I X0 Y0) (ready I Y0 Z0) (ready I X0 Z0).1
    (IntrinsicDirectedAnchor.intrinsic_cocycle I X0 Y0 Z0)

/-- A uniform upper bound on the small increment prevents it from
    bridging an explicitly separated height gap. -/
theorem contradictory {F D H : Family} (P : PlusCuts F D H) (S : Supply H)
    {r s h : Value} (F0 : Upper F r) (D0 : Upper D s)
    (H0 : Lower H h) (R : lt (add r s) h) : False :=
  RelationalTail.disjoint S H0 ((P h).2.mpr ⟨r,s,F0,D0,R⟩)

private theorem zeroRight (h : Value) : Same (add h (atom 0)) h := by
  simp [Same,add,AdjacentSplice.plus,atom]

private theorem undo (h r : Value) : Same (add r (add h (neg r))) h := by
  simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem positiveRoom {r h : Value} (R : lt r h) : ∃ s, lt (atom 0) s ∧ lt (add r s) h := by
  let d := add h (neg r)
  have P : lt (atom 0) d := by
    change 0*d.d<d.v*1
    rw [Int.zero_mul,Int.mul_one]
    exact RationalMeshMean0235.positiveGap R
  let s := RelationalTail.mid (atom 0) d
  have M := TubePatch.middle P
  have S := Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.strict_add M.2 r
  rw [FamilyFTC.sym s r,FamilyFTC.sym d r] at S
  exact ⟨s,M.1,GaugeReplay.carryLt rfl (undo h r) S⟩

theorem narrowArea {p q s : Value} (S : lt (atom 0) s)
    (N : MovingWindow.Near s.d p q) :
    lt (WindowSlope.area p q (RationalProgram.inv (atom 1))) s := by
  have P : (1:Int)≤s.v := by
    change 0*s.d < s.v*1 at S
    rw [Int.zero_mul,Int.mul_one] at S
    exact S
  rw [TernarySecantControl0215.areaEq]
  change lt (RealLinear.mul (SymbolicResidual0015.disp p q) (atom 1)) s
  have E : Same (RealLinear.mul (SymbolicResidual0015.disp p q) (atom 1)) (SymbolicResidual0015.disp p q) := by
    simp [Same,RealLinear.mul,atom]
  apply GaugeReplay.carryLt E.symm rfl
  have J := Int.lt_of_not_ge N.1
  change s.d*(q.v*p.d-p.v*q.d)<p.d*q.d at J
  have H := Int.mul_le_mul_of_nonneg_right P (Int.le_of_lt (Int.mul_pos p.pos q.pos))
  rw [Int.one_mul] at H
  change (q.v*p.d+(-p.v)*q.d)*s.d<s.v*(q.d*p.d)
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm _ s.d,Int.mul_comm q.d p.d]
  exact Int.lt_of_lt_of_le J H

#print axioms narrowArea
#print axioms plus
#print axioms seam
#print axioms contradictory
#print axioms positiveRoom
end CoefficientPole.LogSeamCuts0345
