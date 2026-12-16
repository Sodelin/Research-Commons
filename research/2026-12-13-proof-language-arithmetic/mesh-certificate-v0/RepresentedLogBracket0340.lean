import LogUniformSlope0340
import LogPositivity0335
import IntrinsicWindowTransport
set_option autoImplicit false
namespace CoefficientPole.RepresentedLogBracket0340
open ModulusZone (Value)
open CutHost (Point)
open CutAudit (lt)
open WindowSlope (area le)
open RelationalTail (Late Supply Below Lower Upper Sep lower_cutoff)
open ClosureTag (Inside)
open RealWindow (Span readings)
open RealGrid (guess)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open GaugeReplay (carryLe)
open NamedGraph (Agree constant)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ReciprocalIntegrable0335 (graph integrable)
open RationalProgram (inv)
open SignedOrderCore (positive)
local notation "M" => RealLinear.mul

private theorem band {a b : Value} (A : 0<a.v) : FreeSeam.Box graph a b (inv b) (inv a) := by
  intro x v AX XB E
  have XP := ReciprocalOrder0330.pointPositive A AX
  have BP := ReciprocalOrder0330.pointPositive A (FamilyFTC.trans AX XB)
  exact ⟨carryLe rfl E ((ReciprocalOrder0330.order_iff XP BP).mpr XB),
    carryLe E rfl ((ReciprocalOrder0330.order_iff A XP).mpr AX)⟩

private theorem diffMono {p q x y : Value} (P : le p x) (Q : le y q) :
    le (add y (neg x)) (add q (neg p)) := by
  have H : le (add y (neg x)) (add q (neg x)) := by
    rw [Spike.Stack.symV y (neg x),Spike.Stack.symV q (neg x)]
    exact Spike.Stack.monotone (neg x) Q
  exact Spike.Stack.transV H (Spike.Stack.monotone q (by
    change (-x.v)*p.d ≤ (-p.v)*x.d
    simpa only [Int.neg_mul] using Int.neg_le_neg P))

theorem widthMono {p q x y s : Value} (P : le p x) (Q : le y q) (S : 0≤s.v) :
    le (area x y s) (area p q s) := by
  rw [TernarySecantControl0215.areaEq,TernarySecantControl0215.areaEq]
  have D := diffMono P Q
  let r := add y (neg x)
  let t := add q (neg p)
  change r.v*t.d≤t.v*r.d at D
  change (r.v*s.v)*(t.d*s.d)≤(t.v*s.v)*(r.d*s.d)
  have H := Int.mul_le_mul_of_nonneg_right D (Int.mul_nonneg S (Int.le_of_lt s.pos))
  simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using H

/-- Real endpoints can be sampled independently inside requested one-sided
    cut tests, while the same rational block certifies the represented reading. -/
theorem cofinalBand {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (S : Span a b X Y) {p q : Value} (P : X.L p) (Q : Y.U q) (n : Nat) :
    ∃ w, Late (readings graph a b X Y) n w ∧ le (atom 0) w ∧ le w (area p q (inv a)) := by
  have H := integrable A AB
  have Sup := (WindowRate.restriction H.1 H.2 S).1
  obtain ⟨_,i,Ni,F,R,_⟩ := Sup n
  obtain ⟨j,J⟩ := (RealGrid.complete R).2 (MixedMesh.stage i) (positive i)
  obtain ⟨k,K⟩ := RealGrid.synchronize R (positive i) j
  obtain ⟨l,L⟩ := RealGrid.left P
  obtain ⟨r,M'⟩ := RealGrid.right Q
  let d := max k (max l r)
  obtain ⟨x,X⟩ := RealGrid.supply X d
  obtain ⟨y,Y⟩ := RealGrid.supply Y d
  obtain ⟨w,W,B⟩ := K x y (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) Y)
  have XP := L x (lower_cutoff (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) X)
  have YQ := M' y (lower_cutoff (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) Y)
  have Bounds := FreeSeam.bound (band A) B
  have WXY : le x y := by
    obtain ⟨g,-⟩ := B
    exact StepMesh.ordered g
  have BP := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  have N : le (atom 0) (area x y (inv b)) := by
    change (0:Int)*(area x y (inv b)).d ≤ (area x y (inv b)).v*1
    simp only [Int.zero_mul,Int.mul_one,area]
    exact Int.mul_nonneg (Int.sub_nonneg_of_le WXY)
      (Int.le_of_lt (ReciprocalOrder0330.invPositive BP))
  exact ⟨w,⟨i,Ni,F,R,j,fun v V => ⟨J v w V W,J w v W V⟩⟩,Spike.Stack.transV N Bounds.1,
    Spike.Stack.transV Bounds.2
      (widthMono (Int.le_of_lt XP) (Int.le_of_lt YQ)
        (Int.le_of_lt (ReciprocalOrder0330.invPositive A)))⟩

theorem cofinal {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (S : Span a b X Y) {p q : Value} (P : X.L p) (Q : Y.U q) (n : Nat) :
    ∃ w, Late (readings graph a b X Y) n w ∧ le w (area p q (inv a)) := by
  obtain ⟨w,W,_,U⟩ := cofinalBand A AB S P Q n
  exact ⟨w,W,U⟩

private theorem ready {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HY : Inside a b Y) :
    CalibrationCharacterization.Ready (intrinsic graph HX HY) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) _) (integrable A AB) HX HY

theorem intrinsicBounds {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y) {p q : Value} (P : X.L p) (Q : Y.U q) :
    Below (constant (atom 0)) (intrinsic graph HX HY) ∧
    Below (intrinsic graph HX HY) (constant (area p q (inv a))) := by
  have E := PaddedAnchorChart.strict (anchor_left a) (integrable A AB) HX HY S
  constructor
  · intro j J
    obtain ⟨n,N⟩ := E.2 j J
    obtain ⟨w,W,L,_⟩ := cofinalBand A AB S P Q n
    refine ⟨n,?_⟩
    rintro _ z ⟨_,_,rfl⟩ Z R
    exact N w z W Z (CutMesh.right J L R)
  · intro j J
    obtain ⟨n,N⟩ := E.1 j J
    obtain ⟨w,W,_,U⟩ := cofinalBand A AB S P Q n
    refine ⟨n,?_⟩
    rintro z _ Z ⟨_,_,rfl⟩ R
    exact N z w Z W (CutMesh.left J U R)

private theorem positiveGap {x y : Value} (H : lt x y) : Sep (x.d*y.d) x y := by
  have P : (1:Int)≤ y.v*x.d-x.v*y.d := SignedOrderCore.gap _ _ |>.mp H
  simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt (Int.mul_pos x.pos y.pos))

theorem upperCut {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y)
    {p q r : Value} (P : X.L p) (Q : Y.U q) (R : lt (area p q (inv a)) r) :
    Upper (intrinsic graph HX HY) r := by
  obtain ⟨_,Bound⟩ := intrinsicBounds A AB HX HY S P Q
  let c := area p q (inv a)
  have J := Int.mul_pos (show (0:Int)<2 by decide) (Int.mul_pos c.pos r.pos)
  obtain ⟨n,N⟩ := Bound (2*(c.d*r.d)) J
  refine ⟨_,J,n,fun x X => ?_⟩
  exact (RelationalTail.split (positiveGap R) x).resolve_left
    (N x c X ⟨n,Nat.le_refl _,rfl⟩)

theorem cofinalFloor {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (S : Span a b X Y) {p q : Value} (P : X.U p) (Q : Y.L q) (n : Nat) :
    ∃ w, Late (readings graph a b X Y) n w ∧ le (area p q (inv b)) w := by
  have H := integrable A AB
  obtain ⟨_,i,Ni,F,R,_⟩ := (WindowRate.restriction H.1 H.2 S).1 n
  obtain ⟨j,J⟩ := (RealGrid.complete R).2 (MixedMesh.stage i) (positive i)
  obtain ⟨k,K⟩ := RealGrid.synchronize R (positive i) j
  obtain ⟨l,L⟩ := RealGrid.right P
  obtain ⟨r,M'⟩ := RealGrid.left Q
  let d := max k (max l r)
  obtain ⟨x,X⟩ := RealGrid.supply X d
  obtain ⟨y,Y⟩ := RealGrid.supply Y d
  obtain ⟨w,W,B⟩ := K x y (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) Y)
  have XP := L x (lower_cutoff (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) X)
  have YQ := M' y (lower_cutoff (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) Y)
  have BP := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  exact ⟨w,⟨i,Ni,F,R,j,fun v V => ⟨J v w V W,J w v W V⟩⟩,
    Spike.Stack.transV (widthMono (Int.le_of_lt XP) (Int.le_of_lt YQ)
      (Int.le_of_lt (ReciprocalOrder0330.invPositive BP))) (FreeSeam.bound (band A) B).1⟩

theorem lowerCut {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y)
    {p q r : Value} (P : X.U p) (Q : Y.L q) (R : lt r (area p q (inv b))) :
    Lower (intrinsic graph HX HY) r := by
  have E := PaddedAnchorChart.strict (anchor_left a) (integrable A AB) HX HY S
  let c := area p q (inv b)
  have J := Int.mul_pos (show (0:Int)<2 by decide) (Int.mul_pos r.pos c.pos)
  obtain ⟨n,N⟩ := E.2 (2*(r.d*c.d)) J
  obtain ⟨w,W,L⟩ := cofinalFloor A AB S P Q n
  refine ⟨_,J,n,fun x X => ?_⟩
  have F := (RelationalTail.split (positiveGap R) x).resolve_right
    (fun bad => N w x W X (CutMesh.right J L bad))
  exact F

theorem strictPositive {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y) :
    Lower (intrinsic graph HX HY) (atom 0) := by
  obtain ⟨q,U,L⟩ := S.2.1
  obtain ⟨p,P,V⟩ := X.core.right q U
  have BP := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  apply lowerCut A AB HX HY S V L
  change (0:Int)*(area p q (inv b)).d < (area p q (inv b)).v*1
  simp only [Int.zero_mul,Int.mul_one,area]
  exact Int.mul_pos (Int.sub_pos_of_lt P) (ReciprocalOrder0330.invPositive BP)

private theorem addSep {u v : Value} {k : Int} (O : Sep k (atom 0) v) : Sep k u (add u v) := by
  have H := (FamilyFTC.shiftSep (atom 0) v u k).mpr O
  rw [Spike.Stack.ze,Spike.Stack.symV v u] at H
  exact H

theorem logStrict {a b : Value} {O X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y) :
    AnchoredMean.Up (intrinsic graph HO HX) (intrinsic graph HO HY) := by
  let F := intrinsic graph HO HX
  let G := intrinsic graph HO HY
  let R := intrinsic graph HX HY
  have FC := ready A AB HO HX
  have RC := ready A AB HX HY
  have E := IntrinsicDirectedAnchor.intrinsic_cocycle (integrable A AB) HO HX HY
  obtain ⟨k,K,d,D⟩ := strictPositive A AB HX HY S
  have K2 := Int.mul_pos (show (0:Int)<2 by decide) K
  have K4 := Int.mul_pos (show (0:Int)<2 by decide) K2
  obtain ⟨i,I⟩ := FC.2 (2*k) K2
  obtain ⟨j,J⟩ := E.1 (2*(2*k)) K4
  let n := max d (max i j)
  have ND : d≤n := Nat.le_max_left .. 
  have NI : i≤n := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have NJ : j≤n := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  obtain ⟨u,U⟩ := FC.1 n
  obtain ⟨v,V⟩ := RC.1 n
  have Add := addSep (u:=u) (D v (lower_cutoff ND V))
  have Join := PiecewiseMesh.assemble U V
  refine ⟨_,K4,n,fun x y LX LY => ?_⟩
  have Tail := (RelationalTail.split Add x).resolve_left
    (I x u (lower_cutoff NI LX) (lower_cutoff NI U))
  exact (RelationalTail.split Tail y).resolve_right
    (J (add u v) y (lower_cutoff NJ Join) (lower_cutoff NJ LY))

#print axioms cofinalFloor
#print axioms lowerCut
#print axioms strictPositive
#print axioms logStrict
#print axioms upperCut
#print axioms cofinalBand
#print axioms intrinsicBounds
#print axioms widthMono
#print axioms cofinal
end CoefficientPole.RepresentedLogBracket0340
