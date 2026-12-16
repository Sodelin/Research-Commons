import CertifiedExp0350
import CofinalSameAgreement0215
set_option autoImplicit false
namespace CoefficientPole.ExpWidth0350
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Sep)
open NamedGraph (Agree constant)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open PiecewiseMesh (pair)
open PrimitiveIncrement (difference)
open CalibrationCharacterization (Ready)
open WindowSlope (area le)
open CutAudit (lt)
open ClosureTag (Inside)
open CutHost (Point)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ReciprocalIntegrable0335 (graph integrable)
open RationalProgram (inv)

private theorem constReady (x : Value) : Ready (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,fun j J => ⟨0,?_⟩⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ E
  exact Int.lt_irrefl _ (RelationalTail.pos J E)

theorem exactDifference {F D W : Family} (RF : Ready F) (RD : Ready D) (RW : Ready W)
    {h g : Value} (HF : Agree F (constant h)) (HW : Agree W (constant g)) (S : Agree (pair F D) W) :
    Agree D (constant (add g (neg h))) := by
  have E : MovingSeam.Exact F D (pair F D) := by
    intro n
    obtain ⟨x,X⟩ := RF.1 n
    obtain ⟨y,Y⟩ := RD.1 n
    exact ⟨x,y,X,Y,PiecewiseMesh.assemble X Y⟩
  have A0 := PrimitiveIncrement.exact_increment E RF.2 RD.2 (PiecewiseMesh.close RF.2 RD.2)
  have A := A0.2.2
  have B := PrimitiveIncrement.congr S ⟨RF.2,RF.2⟩
  have C := PrimitiveIncrement.congr HW HF
  have R := PrimitiveIncrement.supply (constReady g).1 (constReady h).1
  have K : Agree (difference (constant g) (constant h)) (constant (add g (neg h))) := by
    apply CofinalSameAgreement0215.agree
      (PrimitiveIncrement.below (constReady g).2 (constReady h).2) (constReady _).2
    intro n
    exact ⟨_,_,PrimitiveIncrement.late.mpr ⟨g,h,⟨n,Nat.le_refl _,rfl⟩,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,
      ⟨n,Nat.le_refl _,rfl⟩,rfl⟩
  exact NamedGraph.trans A0.1 ⟨A.2,A.1⟩
    (NamedGraph.trans (PrimitiveIncrement.supply RW.1 RF.1) B (NamedGraph.trans R C K))

theorem lowerRepresentedWidth {a b h g p q : Value} {O X Y : Point}
    (A : 0<a.v) (AB : lt a b) (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    (XY : CutHost.less X Y) (P : X.U p) (Q : Y.L q)
    (F : Agree (intrinsic graph HO HX) (constant h)) (W : Agree (intrinsic graph HO HY) (constant g)) :
    le (area p q (inv b)) (add g (neg h)) := by
  have I := integrable A AB
  have D := exactDifference (LogSeamCuts0345.ready I HO HX) (LogSeamCuts0345.ready I HX HY)
    (LogSeamCuts0345.ready I HO HY) F W (IntrinsicDirectedAnchor.intrinsic_cocycle I HO HX HY)
  have S : RealWindow.Span a b X Y := ⟨HX.1,XY,HY.2⟩
  have E := PaddedAnchorChart.strict (anchor_left a) I HX HY S
  have Cap : Below (constant (area p q (inv b))) (intrinsic graph HX HY) := by
    intro j J
    obtain ⟨n,N⟩ := E.2 j J
    obtain ⟨w,W,L⟩ := RepresentedLogBracket0340.cofinalFloor A AB S P Q n
    refine ⟨n,?_⟩
    rintro _ x ⟨_,_,rfl⟩ X R
    exact N w x W X (CutMesh.right J L R)
  let c := area p q (inv b)
  let e := add g (neg h)
  have BelowC : Below (constant c) (constant e) :=
    (RelationalTail.compare_iff (constReady c).1 (constReady e).1 (constReady c).2 (constReady e).2).mpr
      (fun p L => RelationalTail.lower_transfer (LogSeamCuts0345.ready I HX HY).1 D.1
        (RelationalTail.lower_transfer (constReady c).1 Cap L))
  apply Int.le_of_not_gt
  intro Bad
  have J := Int.mul_pos e.pos c.pos
  obtain ⟨n,N⟩ := BelowC (e.d*c.d) J
  have P : (1:Int) ≤ c.v*e.d-e.v*c.d := (SignedOrderCore.gap _ _).mp Bad
  have R : Sep (e.d*c.d) e c := by
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt J)
  exact N c e ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ R

/-- An interior rational width at physical precision j forces the
    height separation at precision j*b.v; b is just the common finite
    upper endpoint, and can be chosen independently of the names. -/
theorem inverseSeparation {a b h g p q : Value} {O X Y : Point}
    (A : 0<a.v) (AB : lt a b) (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    (P : X.U p) (Q : Y.L q) {j : Int} (J : 0<j) (PQ : Sep j p q)
    (F : Agree (intrinsic graph HO HX) (constant h)) (W : Agree (intrinsic graph HO HY) (constant g)) :
    Sep (j*b.v) h g := by
  have H := RelationalTail.pos J PQ
  have L := lowerRepresentedWidth A AB HO HX HY ⟨q,CutAudit.up X.core (Int.le_of_lt H) P,Q⟩ P Q F W
  have BP := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  have K := Int.mul_pos J BP
  have E : Sep (j*b.v) (MovingWindow.atom 0) (area p q (inv b)) := by
    rw [ReciprocalOrder0330.invPos BP]
    change (1:Int)*((q.d*p.d)*b.v) ≤ (j*b.v)*(((q.v*p.d-p.v*q.d)*b.d)*1-0*((q.d*p.d)*b.v))
    simp only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero]
    have G := Int.mul_le_mul_of_nonneg_right PQ (Int.le_of_lt BP)
    have T : (1:Int)≤b.d := Int.add_one_le_iff.mpr b.pos
    have D := Int.mul_pos K (Int.sub_pos_of_lt H)
    have R := Int.mul_le_mul_of_nonneg_left T (Int.le_of_lt D)
    exact Int.le_trans
      (by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using G)
      (by simpa only [Int.mul_one,Int.mul_assoc] using R)
  have C : Same (add h (neg h)) (MovingWindow.atom 0) := by
    simp only [Same,add,AdjacentSplice.plus,neg,MovingWindow.atom,Int.mul_one,Int.zero_mul,
      Int.neg_mul]
    exact PairArithmetic.inverse _
  exact (FamilyFTC.shiftSep h g (neg h) _).mp (GaugeReplay.carrySep C.symm rfl (CutMesh.right K L E))

/-- Exact rational distance inequality behind the inverse modulus:
    (q−p) ≤ b(g−h).  Unlike the integer precision it retains the
    denominator of the rational chart endpoint b. -/
theorem inverseWidth {a b h g p q : Value} {O X Y : Point}
    (A : 0<a.v) (AB : lt a b) (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    (XY : CutHost.less X Y) (P : X.U p) (Q : Y.L q)
    (F : Agree (intrinsic graph HO HX) (constant h)) (W : Agree (intrinsic graph HO HY) (constant g)) :
    le (add q (neg p)) (RealLinear.mul (add g (neg h)) b) := by
  let l := area p q (inv b)
  let u := add g (neg h)
  have L : le l u := lowerRepresentedWidth A AB HO HX HY XY P Q F W
  have BP := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  have R : le (RealLinear.mul l b) (RealLinear.mul u b) := by
    change l.v*u.d≤u.v*l.d at L
    change (l.v*b.v)*(u.d*b.d)≤(u.v*b.v)*(l.d*b.d)
    simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using
      Int.mul_le_mul_of_nonneg_right L (Int.le_of_lt (Int.mul_pos BP b.pos))
  have E : Same (RealLinear.mul l b) (add q (neg p)) := by
    change Same (RealLinear.mul (area p q (inv b)) b) (add q (neg p))
    rw [TernarySecantControl0215.areaEq,ReciprocalOrder0330.invPos BP]
    change Same (RealLinear.mul (RealLinear.mul (add q (neg p)) ⟨b.d,b.v,BP⟩) b) (add q (neg p))
    simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  exact GaugeReplay.carryLe E rfl R

#print axioms inverseWidth
#print axioms inverseSeparation
#print axioms exactDifference
#print axioms lowerRepresentedWidth
end CoefficientPole.ExpWidth0350
