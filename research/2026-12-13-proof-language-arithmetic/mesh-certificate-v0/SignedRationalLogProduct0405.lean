import SignedLogRepresented0350
import LogMultiplication0335
set_option autoImplicit false
namespace CoefficientPole.SignedRationalLogProduct0405
open ModulusZone (Value)
open MovingWindow (atom)
open CutHost (rat)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open AdjacentSplice (Same)
open NamedGraph (Agree constant)
open OrientedCut (reverse)
open PiecewiseMesh (pair)
open PolynomialAffineCompiler (affine)
open LogPositivity0335 (interval)
open LogReciprocity0350 (log)
open ReciprocalIntegrable0335 (graph integrable)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open SignedOrderCore (weak refl)
local notation "M" => RealLinear.mul

def between (x y : Value) : RelationalTail.Family :=
  if lt x y then interval x y else
    if lt y x then reverse (interval y x) else constant (atom 0)

theorem betweenForward {x y : Value} (P : lt x y) : between x y = interval x y := if_pos P

theorem betweenBackward {x y : Value} (P : lt y x) : between x y = reverse (interval y x) := by
  have N : ¬lt x y := fun H => Int.not_le_of_gt P (weak H)
  unfold between
  rw [if_neg N,if_pos P]

theorem betweenEqual {x y : Value} (E : Same x y) : between x y = constant (atom 0) := by
  have N : ¬lt x y := fun H => Int.not_le_of_gt H (GaugeReplay.carryLe E rfl (refl _))
  have P : ¬lt y x := fun H => Int.not_le_of_gt H (GaugeReplay.carryLe rfl E (refl _))
  unfold between
  rw [if_neg N,if_neg P]

private theorem affineOne (x : Value) : Same (affine (atom 0) x (atom 1)) x := by
  rw [affine,Spike.Stack.ze]
  simp [Same,RealLinear.mul,atom]

private theorem affineProduct (x y : Value) : Same (affine (atom 0) x y) (M x y) := by
  rw [affine,Spike.Stack.ze]
  simp [Same,RealLinear.mul,Int.mul_comm]

private theorem mulOne (x : Value) : Same (M x (atom 1)) x := by
  simp [Same,RealLinear.mul,atom]

/-- The signed integral from x to x*y is log(y), including y<1,
    for which both intervals are reversed. -/
theorem scaleSigned {x y : Value} (X : 0<x.v) (Y : 0<y.v) :
    Agree (log y) (between x (M x y)) := by
  by_cases F : lt (atom 1) y
  · have H := GaugeReplay.carryLt (affineOne x) (affineProduct x y)
      (PolynomialPointSubstitution.rational_pos (r:=atom 0) F X)
    rw [LogReciprocity0350.above F,betweenForward H]
    exact LogReciprocity0350.scale X X H (affineOne x) (affineProduct x y)
  by_cases R : lt y (atom 1)
  · have H := GaugeReplay.carryLt (affineProduct x y) (affineOne x)
      (PolynomialPointSubstitution.rational_pos (r:=atom 0) R X)
    rw [LogReciprocity0350.below R,betweenBackward H]
    exact OrientedCompletedIncrement0225.reverseAgree
      (LogReciprocity0350.scale X (Int.mul_pos X Y) H (affineProduct x y) (affineOne x))
  have E : Same y (atom 1) := Int.le_antisymm (Int.le_of_not_gt F) (Int.le_of_not_gt R)
  have F0 : Same (M x y) x := AdjacentSplice.same_trans
    (CubicTiltFTC.prod (show Same x x from rfl) E) (mulOne x)
  have V := (LogReciprocity0350.ready Y).2
  rw [LogReciprocity0350.one E] at V ⊢
  rw [betweenEqual F0.symm]
  exact ⟨V,V⟩

/-- A represented signed interval agrees with the rational signed
    readout, independently of the containing positive chart. -/
theorem represented {a b x y : Value} (A : 0<a.v) (AB : lt a b)
    (AX : le a x) (XB : le x b) (AY : le a y) (YB : le y b)
    (X : Inside a b (rat x)) (Y : Inside a b (rat y)) :
    Agree (between x y) (intrinsic graph X Y) := by
  by_cases F : lt x y
  · rw [betweenForward F]
    exact LogRepresentedRational0345.anchor A AB X Y AX F YB
  by_cases R : lt y x
  · rw [betweenBackward R]
    have H := LogRepresentedRational0345.anchor A AB Y X AY R XB
    have E := IntrinsicDirectedAnchor.intrinsic_reflection (integrable A AB) Y X
    exact NamedGraph.trans (OrientedCut.supply (LogSeamCuts0345.ready (integrable A AB) Y X).1)
      (OrientedCompletedIncrement0225.reverseAgree H) ⟨E.2,E.1⟩
  have E : Same x y := Int.le_antisymm (Int.le_of_not_gt R) (Int.le_of_not_gt F)
  rw [betweenEqual E]
  have H := PaddedAnchorChart.directed_read (anchor_left a) (integrable A AB) X Y
    (DirectedWindowCalculus.Orientation.equal (SignedLogRepresented0350.rationalSame E))
  exact ⟨H.2,H.1⟩

private theorem common (x y : Value) (X : 0<x.v) (Y : 0<y.v) :
    ∃ a b, 0<a.v ∧ lt a b ∧ le a (atom 1) ∧ le (atom 1) b ∧
      le a x ∧ le x b ∧ le a y ∧ le y b := by
  obtain ⟨u,U1,UX,UE⟩ := BoundedSeam.smaller (atom 1) x
  obtain ⟨a,AU,AY,AE⟩ := BoundedSeam.smaller u y
  have UP := UE.elim (fun H => H.symm ▸ (by decide : 0<(atom 1).v)) (fun H => H.symm ▸ X)
  have AP := AE.elim (fun H => H.symm ▸ UP) (fun H => H.symm ▸ Y)
  have R : ∃ b, lt (atom 1) b ∧ le x b ∧ le y b := by
    rcases Int.le_total (x.v*y.d) (y.v*x.d) with H|H
    · by_cases Y0 : lt (atom 1) y
      · exact ⟨y,Y0,H,refl _⟩
      · have Y1 : le y (atom 1) := Int.le_of_not_gt Y0
        exact ⟨atom 2,by decide,FamilyFTC.trans H (FamilyFTC.trans Y1 (by decide : le (atom 1) (atom 2))),
          FamilyFTC.trans Y1 (by decide : le (atom 1) (atom 2))⟩
    · by_cases X0 : lt (atom 1) x
      · exact ⟨x,X0,refl _,H⟩
      · have X1 : le x (atom 1) := Int.le_of_not_gt X0
        exact ⟨atom 2,by decide,FamilyFTC.trans X1 (by decide : le (atom 1) (atom 2)),
          FamilyFTC.trans H (FamilyFTC.trans X1 (by decide : le (atom 1) (atom 2)))⟩
  obtain ⟨b,B, XB,YB⟩ := R
  have A1 := FamilyFTC.trans AU U1
  exact ⟨a,b,AP,TubePatch.larger A1 B,A1,weak B,FamilyFTC.trans AU UX,XB,AY,YB⟩

theorem product {x y : Value} (X : 0<x.v) (Y : 0<y.v) :
    Agree (pair (log x) (log y)) (log (M x y)) := by
  let z := M x y
  have Z : 0<z.v := Int.mul_pos X Y
  obtain ⟨a,b,A,AB,A1,B1,AX,XB,AZ,ZB⟩ := common x z X Z
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  let U := ChartFreeDirectedFTC.inside_rat AX XB
  let V := ChartFreeDirectedFTC.inside_rat AZ ZB
  have I := integrable A AB
  have U0 := SignedLogRepresented0350.agrees A AB A1 B1 AX XB O U
  have V0 := SignedLogRepresented0350.agrees A AB A1 B1 AZ ZB O V
  have W := represented A AB AX XB AZ ZB U V
  have MID : RelationalTail.Supply (between x z) := by
    intro n
    -- Transfer supply directly using the canonical interval cases.
    unfold between
    split
    · rename_i F
      exact (ReciprocalIntegrable0335.ready X F).1 n
    split
    · rename_i F
      exact OrientedCut.supply (ReciprocalIntegrable0335.ready Z F).1 n
    · exact ⟨atom 0,n,Nat.le_refl _,rfl⟩
  have Y1 := NamedGraph.trans MID (scaleSigned X Y) W
  have S := PiecewiseMesh.supply.mpr ⟨(LogSeamCuts0345.ready I O U).1,(LogSeamCuts0345.ready I U V).1⟩
  have C := IntrinsicDirectedAnchor.intrinsic_cocycle I O U V
  exact NamedGraph.trans (LogSeamCuts0345.ready I O V).1
    (NamedGraph.trans S (DirectedWindowCalculus.pair_agree U0 Y1) C) ⟨V0.2,V0.1⟩

#print axioms scaleSigned
#print axioms represented
#print axioms product
end CoefficientPole.SignedRationalLogProduct0405
