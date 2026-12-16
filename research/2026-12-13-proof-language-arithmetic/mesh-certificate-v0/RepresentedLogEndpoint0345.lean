import RepresentedLogBracket0340
set_option autoImplicit false
namespace CoefficientPole.RepresentedLogEndpoint0345
open ModulusZone (Value)
open CutHost (Point rat)
open CutAudit (lt)
open WindowSlope (area le)
open RelationalTail (Late Supply Below Upper Sep lower_cutoff)
open ClosureTag (Inside)
open RealWindow (Span readings)
open RealGrid (guess)
open NamedGraph (constant)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ReciprocalIntegrable0335 (graph integrable)
open RationalProgram (inv)
open SignedOrderCore (positive)
open GaugeReplay (carryLe)

def LowerSamples (X : Point) (p : Value) : Prop :=
  ∀ n, ∃ x, Late (guess X) n x ∧ le p x

def UpperSamples (Y : Point) (q : Value) : Prop :=
  ∀ n, ∃ y, Late (guess Y) n y ∧ le y q

theorem cutLower {X : Point} {p : Value} (P : X.L p) : LowerSamples X p := by
  obtain ⟨i,I⟩ := RealGrid.left P
  intro n
  obtain ⟨x,X⟩ := RealGrid.supply X (max n i)
  exact ⟨x,lower_cutoff (Nat.le_max_left ..) X,Int.le_of_lt (I x (lower_cutoff (Nat.le_max_right ..) X))⟩

theorem cutUpper {Y : Point} {q : Value} (Q : Y.U q) : UpperSamples Y q := by
  obtain ⟨i,I⟩ := RealGrid.right Q
  intro n
  obtain ⟨y,Y⟩ := RealGrid.supply Y (max n i)
  exact ⟨y,lower_cutoff (Nat.le_max_left ..) Y,Int.le_of_lt (I y (lower_cutoff (Nat.le_max_right ..) Y))⟩

theorem ratLower (p : Value) : LowerSamples (rat p) p :=
  fun n => ⟨p,RealGrid.fixed p n,Int.le_refl _⟩

theorem ratUpper (q : Value) : UpperSamples (rat q) q :=
  fun n => ⟨q,RealGrid.fixed q n,Int.le_refl _⟩

private theorem band {a b : Value} (A : 0<a.v) : FreeSeam.Box graph a b (inv b) (inv a) := by
  intro x v AX XB E
  have XP := ReciprocalOrder0330.pointPositive A AX
  have BP := ReciprocalOrder0330.pointPositive A (FamilyFTC.trans AX XB)
  exact ⟨carryLe rfl E ((ReciprocalOrder0330.order_iff XP BP).mpr XB),
    carryLe E rfl ((ReciprocalOrder0330.order_iff A XP).mpr AX)⟩

/-- Numerical witness grid closes on the exact rational endpoint whenever
    that endpoint is a rational point; no outer gap is spent there. -/
theorem cofinal {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (S : Span a b X Y) {p q : Value} (P : LowerSamples X p) (Q : UpperSamples Y q) (n : Nat) :
    ∃ w, Late (readings graph a b X Y) n w ∧ le w (area p q (inv a)) := by
  have H := integrable A AB
  obtain ⟨_,i,Ni,F,R,_⟩ := (WindowRate.restriction H.1 H.2 S).1 n
  obtain ⟨j,J⟩ := (RealGrid.complete R).2 (MixedMesh.stage i) (positive i)
  obtain ⟨k,K⟩ := RealGrid.synchronize R (positive i) j
  obtain ⟨x,X,XP⟩ := P k
  obtain ⟨y,Y,YQ⟩ := Q k
  obtain ⟨w,W,B⟩ := K x y X Y
  exact ⟨w,⟨i,Ni,F,R,j,fun v V => ⟨J v w V W,J w v W V⟩⟩,
    Spike.Stack.transV (FreeSeam.bound (band A) B).2
      (RepresentedLogBracket0340.widthMono XP YQ
        (Int.le_of_lt (ReciprocalOrder0330.invPositive A)))⟩

theorem cap {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y) {p q : Value}
    (P : LowerSamples X p) (Q : UpperSamples Y q) :
    Below (intrinsic graph HX HY) (constant (area p q (inv a))) := by
  have E := PaddedAnchorChart.strict (anchor_left a) (integrable A AB) HX HY S
  intro j J
  obtain ⟨n,N⟩ := E.1 j J
  obtain ⟨w,W,U⟩ := cofinal A AB S P Q n
  refine ⟨n,?_⟩
  rintro z _ Z ⟨_,_,rfl⟩ R
  exact N z w Z W (CutMesh.left J U R)

private theorem positiveGap {x y : Value} (H : lt x y) : Sep (x.d*y.d) x y := by
  have P : (1:Int)≤ y.v*x.d-x.v*y.d := SignedOrderCore.gap _ _ |>.mp H
  simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt (Int.mul_pos x.pos y.pos))

theorem upper {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y) {p q r : Value}
    (P : LowerSamples X p) (Q : UpperSamples Y q) (R : lt (area p q (inv a)) r) :
    Upper (intrinsic graph HX HY) r := by
  have Bound := cap A AB HX HY S P Q
  let c := area p q (inv a)
  have J := Int.mul_pos (show (0:Int)<2 by decide) (Int.mul_pos c.pos r.pos)
  obtain ⟨n,N⟩ := Bound (2*(c.d*r.d)) J
  refine ⟨_,J,n,fun x X => ?_⟩
  exact (RelationalTail.split (positiveGap R) x).resolve_left
    (N x c X ⟨n,Nat.le_refl _,rfl⟩)

theorem upperLeft {a b p q r : Value} {Y : Point} (A : 0<a.v) (AB : lt a b)
    (HP : Inside a b (rat p)) (HY : Inside a b Y) (PY : Y.L p) (YQ : Y.U q)
    (R : lt (area p q (inv a)) r) : Upper (intrinsic graph HP HY) r :=
  upper A AB HP HY ⟨HP.1,CutHost.left.mpr PY,HY.2⟩ (ratLower p) (cutUpper YQ) R

theorem upperRight {a b p q r : Value} {X : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HQ : Inside a b (rat q)) (PX : X.L p) (XQ : X.U q)
    (R : lt (area p q (inv a)) r) : Upper (intrinsic graph HX HQ) r :=
  upper A AB HX HQ ⟨HX.1,CutHost.right.mpr XQ,HQ.2⟩ (cutLower PX) (ratUpper q) R

/-- Computable input precision for a requested strictly positive
    output cap. The integer budgets come from the two denominators. -/
theorem precisionCap {a p q r : Value} (A : 0<a.v) (R : 0<r.v)
    (N : MovingWindow.Near (r.d*a.d) p q) : lt (area p q (inv a)) r := by
  have H := Int.lt_of_not_ge N.1
  change (r.d*a.d)*(q.v*p.d-p.v*q.d)<p.d*q.d at H
  rw [ReciprocalOrder0330.invPos A]
  change ((q.v*p.d-p.v*q.d)*a.d)*r.d < r.v*((q.d*p.d)*a.v)
  have B : (1:Int) ≤ r.v*a.v := Int.add_one_le_iff.mpr (Int.mul_pos R A)
  have T := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt (Int.mul_pos p.pos q.pos))
  exact Int.lt_of_lt_of_le
    (by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using H)
    (by simpa only [Int.one_mul,Int.mul_one,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using T)

theorem narrowLeft {a b p q r : Value} {Y : Point} (A : 0<a.v) (AB : lt a b)
    (HP : Inside a b (rat p)) (HY : Inside a b Y) (PY : Y.L p) (YQ : Y.U q)
    (R : 0<r.v) (N : MovingWindow.Near (r.d*a.d) p q) :
    Upper (intrinsic graph HP HY) r :=
  upperLeft A AB HP HY PY YQ (precisionCap A R N)

theorem narrowRight {a b p q r : Value} {X : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HQ : Inside a b (rat q)) (PX : X.L p) (XQ : X.U q)
    (R : 0<r.v) (N : MovingWindow.Near (r.d*a.d) p q) :
    Upper (intrinsic graph HX HQ) r :=
  upperRight A AB HX HQ PX XQ (precisionCap A R N)

#print axioms precisionCap
#print axioms narrowLeft
#print axioms narrowRight
#print axioms ratLower
#print axioms ratUpper
#print axioms cofinal
#print axioms cap
#print axioms upperLeft
#print axioms upperRight
end CoefficientPole.RepresentedLogEndpoint0345
