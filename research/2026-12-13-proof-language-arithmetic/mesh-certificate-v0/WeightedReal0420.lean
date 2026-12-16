import ActualExpDerivative0415
import NonlinearTaggedPush0305
import MixedSeamClamp0320
import PacketMeshExact
set_option autoImplicit false
namespace CoefficientPole.WeightedReal0420
open ModulusZone (Value)
open WindowSlope (area le)
open MovingWindow (Near)
open RelationalTail (Family Late Supply lower_cutoff)
open OptionalTailBudget (AbsAtMost)
open GaugeLedger (unit telescope)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryLe carryAdd)
open AdjacentSplice (Same same_trans)
open MetricChart (Close)
open PiecewiseMesh (pair assemble)
open WidthCancel (scaled)
open PrimitiveIncrement (difference)

private theorem nearAbs {e : Int} (E : 0<e) {u v : Value} (B : Near e u v) :
    AbsAtMost (unit E) (add u (neg v)) := by
  obtain ⟨F,G⟩ := B
  have L := Int.le_of_lt (Int.lt_of_not_ge G)
  have R := Int.le_of_lt (Int.lt_of_not_ge F)
  change e*(u.v*v.d-v.v*u.d)≤v.d*u.d at L
  change e*(v.v*u.d-u.v*v.d)≤u.d*v.d at R
  constructor
  · change (u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul]
    simpa only [Int.mul_comm] using L
  · change -(u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [show -v.v*u.d= -(v.v*u.d) from Int.neg_mul ..,←Int.sub_eq_add_neg,Int.neg_sub,Int.one_mul]
    simpa only [Int.mul_comm] using R

private theorem scaleLe {y z u v : Value} (YZ : le y z) (UV : le u v) :
    le (area y z u) (area y z v) := by
  let d := AdjacentSplice.delta z y
  have W : 0≤d := Int.sub_nonneg_of_le YZ
  have P := Int.mul_le_mul_of_nonneg_left UV
    (Int.mul_nonneg W (Int.le_of_lt (Int.mul_pos z.pos y.pos)))
  change d*u.v*((z.d*y.d)*v.d)≤d*v.v*((z.d*y.d)*u.d)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using P

private theorem absRecode {u v z w : Value} (E : Same u v) (R : Same z w)
    (A : AbsAtMost z u) : AbsAtMost w v :=
  ⟨carryLe E R A.1,carryLe (WindowPacket.neg_same E) R A.2⟩

private theorem areaNeg (y z v : Value) : Same (area y z (neg v)) (neg (area y z v)) := by
  simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]

theorem cellAbs {y z u v : Value} {e : Int} (YZ : le y z) (E : 0<e)
    (H : Near e u v) :
    AbsAtMost (area y z (unit E)) (add (area y z u) (neg (area y z v))) := by
  have P := nearAbs E H
  exact absRecode (same_trans (GaugeLedger.linear y z u (neg v)) (carryAdd rfl (areaNeg ..))) rfl
    ⟨scaleLe YZ P.1,carryLe (areaNeg ..) rfl (scaleLe YZ P.2)⟩

/-- Coordinated rational witnesses for independent represented cells.
    The caller supplies no rational tags or sample selectors. -/
def Cell {e : Int} (E : 0<e) (X Y F G : Family) : Prop :=
  ∃ n : Nat, ∀ i, n≤i → ∀ x y, Late X i x → Late Y i y → le x y →
    ∃ f g, Late F i f ∧ Late G i g ∧ AbsAtMost (area x y (unit E)) (add f (neg g))

def Ordered (X Y : Family) : Prop :=
  ∃ n : Nat, ∀ x y, Late X n x → Late Y n y → le x y

theorem ordered {X Y : Family} (H : AnchoredMean.Up X Y) : Ordered X Y := by
  obtain ⟨e,E,n,N⟩ := H
  exact ⟨n,fun x y X Y => Int.le_of_lt (RelationalTail.pos E (N x y X Y))⟩

theorem ofOrdinates {e : Int} (E : 0<e) {X Y F G : Family}
    (SF : Supply F) (SG : Supply G) (C : Close e F G) :
    Cell E X Y (scaled X Y F) (scaled X Y G) := by
  obtain ⟨n,N⟩ := C
  refine ⟨n,fun i I x y X Y XY => ?_⟩
  obtain ⟨f,F⟩ := SF i
  obtain ⟨g,G⟩ := SG i
  exact ⟨area x y f,area x y g,⟨i,Nat.le_refl _,x,y,f,X,Y,F,rfl⟩,
    ⟨i,Nat.le_refl _,x,y,g,X,Y,G,rfl⟩,cellAbs XY E (N f g (lower_cutoff I F) (lower_cutoff I G))⟩

/-- The exact per-cell primitive increment, contrasted with a score
    from an independently named ordinate approximating the secant.
    Width is multiplied after comparison; there is no reciprocal-width
    loss and no assumption of a rational-valued primitive or integrand. -/
theorem ofRate {e : Int} (E : 0<e) {X Y F G D : Family}
    (SF : Supply F) (SG : Supply G) (SD : Supply D)
    (XY : AnchoredMean.Up X Y) (C : Close e (SignedQuotient.rate X F Y G) D) :
    Cell E X Y (difference G F) (scaled X Y D) := by
  obtain ⟨k,K,n,N⟩ := XY
  obtain ⟨m,M⟩ := C
  refine ⟨max n m,fun i I x y XL YL WH => ?_⟩
  have NI := Nat.le_trans (Nat.le_max_left n m) I
  have MI := Nat.le_trans (Nat.le_max_right n m) I
  have O := RelationalTail.pos K (N x y (lower_cutoff NI XL) (lower_cutoff NI YL))
  obtain ⟨f,FL⟩ := SF i
  obtain ⟨g,GL⟩ := SG i
  obtain ⟨d,DL⟩ := SD i
  let r := RawRatio.rising x y (add g (neg f)) O
  have R : Same (area x y r) (add g (neg f)) := (RawRatio.rising_iff O).mp rfl
  have Q : Late (SignedQuotient.rate X F Y G) i r :=
    SignedQuotient.late.mpr ⟨x,f,y,g,XL,FL,YL,GL,(fun S => Int.not_le_of_gt O (S ▸ Int.le_refl _)),R⟩
  have T := M r d (lower_cutoff MI Q) (lower_cutoff MI DL)
  exact ⟨add g (neg f),area x y d,PrimitiveIncrement.late.mpr ⟨g,f,GL,FL,rfl⟩,
    ⟨i,Nat.le_refl _,x,y,d,XL,YL,DL,rfl⟩,
    absRecode (carryAdd R rfl) rfl (cellAbs WH E T)⟩

private theorem reorder (f g u v : Value) :
    Same (add (add f (neg g)) (add u (neg v))) (add (add f u) (neg (add g v))) := by
  simp only [Same,add,AdjacentSplice.plus,neg,Int.neg_add,Int.add_mul,Int.mul_add,Int.neg_mul,
    Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  simp only [Int.add_assoc,Int.add_comm,Int.add_left_comm]

theorem join {e : Int} (E : 0<e) {X Y Z F G U V : Family}
    (SY : Supply Y) (XY : Ordered X Y) (YZ : Ordered Y Z)
    (H : Cell E X Y F G) (K : Cell E Y Z U V) :
    Cell E X Z (pair F U) (pair G V) := by
  obtain ⟨a,A⟩ := XY
  obtain ⟨b,B⟩ := YZ
  obtain ⟨c,C⟩ := H
  obtain ⟨d,D⟩ := K
  refine ⟨max (max a b) (max c d),fun i I x z X Z _ => ?_⟩
  have AI := Nat.le_trans (Nat.le_trans (Nat.le_max_left a b) (Nat.le_max_left (max a b) (max c d))) I
  have BI := Nat.le_trans (Nat.le_trans (Nat.le_max_right a b) (Nat.le_max_left (max a b) (max c d))) I
  have CI := Nat.le_trans (Nat.le_trans (Nat.le_max_left c d) (Nat.le_max_right (max a b) (max c d))) I
  have DI := Nat.le_trans (Nat.le_trans (Nat.le_max_right c d) (Nat.le_max_right (max a b) (max c d))) I
  obtain ⟨y,Y⟩ := SY i
  obtain ⟨f,g,F,G,W⟩ := C i CI x y X Y (A x y (lower_cutoff AI X) (lower_cutoff AI Y))
  obtain ⟨u,v,U,V,P⟩ := D i DI y z Y Z (B y z (lower_cutoff BI Y) (lower_cutoff BI Z))
  exact ⟨add f u,add g v,assemble F U,assemble G V,
    absRecode (reorder f g u v) (telescope x y z (unit E)) (OptionalTailBudget.abs_add W P)⟩

inductive Tree {e : Int} (E : 0<e) : Family → Family → Family → Family → Prop
  | leaf {X Y F G} : Cell E X Y F G → Tree E X Y F G
  | fork {X Y Z F G U V} : Supply Y → Ordered X Y → Ordered Y Z →
      Tree E X Y F G → Tree E Y Z U V → Tree E X Z (pair F U) (pair G V)

theorem telescopeTree {e : Int} (E : 0<e) {X Y F G : Family}
    (T : Tree E X Y F G) : Cell E X Y F G := by
  induction T with
  | leaf H => exact H
  | fork S XY YZ _ _ H K => exact join E S XY YZ H K

theorem cofinal {e : Int} (E : 0<e) {X Y F G : Family}
    (T : Tree E X Y F G) (SX : Supply X) (SY : Supply Y) (XY : Ordered X Y) (n : Nat) :
    ∃ x y f g, Late X n x ∧ Late Y n y ∧ Late F n f ∧ Late G n g ∧
      AbsAtMost (area x y (unit E)) (add f (neg g)) := by
  obtain ⟨i,I⟩ := XY
  obtain ⟨j,J⟩ := telescopeTree E T
  let k := max n (max i j)
  have IK := Nat.le_trans (Nat.le_max_left i j) (Nat.le_max_right n (max i j))
  have JK := Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_right n (max i j))
  have NK := Nat.le_max_left n (max i j)
  obtain ⟨x,X⟩ := SX k
  obtain ⟨y,Y⟩ := SY k
  obtain ⟨f,g,F,G,B⟩ := J k JK x y X Y (I x y (lower_cutoff IK X) (lower_cutoff IK Y))
  exact ⟨x,y,f,g,lower_cutoff NK X,lower_cutoff NK Y,lower_cutoff NK F,lower_cutoff NK G,B⟩

def EndBound (B : Int) (X Y : Family) : Prop :=
  ∃ n : Nat, (∀ x, Late X n x → FiniteIntervalBounds.Bounded B x) ∧
    (∀ y, Late Y n y → FiniteIntervalBounds.Bounded B y)

/-- A root width bound converts the entire tree's error into any
    specified numerical precision. The cutoff pays only for the whole
    interval, with no factor involving the number of leaves. -/
theorem cofinalNear {e j B : Int} (E : 0<e) (J : 0<j) {X Y F G : Family}
    (T : Tree E X Y F G) (SX : Supply X) (SY : Supply Y) (XY : Ordered X Y)
    (W : EndBound B X Y) (Budget : j*(B+B)+1≤e) (n : Nat) :
    ∃ f g, Late F n f ∧ Late G n g ∧ Near j f g := by
  obtain ⟨i,I,K⟩ := W
  obtain ⟨x,y,f,g,X,Y,F,G,H⟩ := cofinal E T SX SY XY (max n i)
  have P := PacketMeshExact.width_budget J (I x (lower_cutoff (Nat.le_max_right ..) X))
    (K y (lower_cutoff (Nat.le_max_right ..) Y))
  have D := Int.mul_le_mul_of_nonneg_right Budget (Int.le_of_lt (Int.mul_pos y.pos x.pos))
  have B := Int.lt_of_lt_of_le P D
  obtain ⟨U,V⟩ := MixedSeamClamp0320.brackets H
  exact ⟨f,g,lower_cutoff (Nat.le_max_left ..) F,lower_cutoff (Nat.le_max_left ..) G,
     ⟨GaugeLedger.small J E B V,GaugeLedger.small J E B U⟩⟩

theorem close {e j B : Int} (E : 0<e) (J : 0<j) {X Y F G : Family}
    (T : Tree E X Y F G) (SX : Supply X) (SY : Supply Y) (XY : Ordered X Y)
    (W : EndBound B X Y) (CF : RelationalTail.Cauchy F) (CG : RelationalTail.Cauchy G)
    (Budget : (2*(2*j))*(B+B)+1≤e) :
    Close j F G := by
  have Two : (0:Int)<2 := by decide
  have J2 := Int.mul_pos Two J
  have J4 := Int.mul_pos Two J2
  obtain ⟨i,I⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree F F from ⟨CF,CF⟩) J2
  obtain ⟨k,K⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree G G from ⟨CG,CG⟩) J4
  obtain ⟨u,v,U,V,P⟩ := cofinalNear E J4 T SX SY XY W Budget (max i k)
  refine ⟨max i k,fun f g F G => ?_⟩
  exact TubeAtlas.near_join
    (I f u (lower_cutoff (Nat.le_max_left ..) F) (lower_cutoff (Nat.le_max_left ..) U))
    (TubeAtlas.near_join P (K v g (lower_cutoff (Nat.le_max_right ..) V) (lower_cutoff (Nat.le_max_right ..) G)))

theorem closeCell {e j B : Int} (E : 0<e) (J : 0<j) {X Y F G : Family}
    (C : Cell E X Y F G) (SX : Supply X) (SY : Supply Y) (XY : Ordered X Y)
    (W : EndBound B X Y) (CF : RelationalTail.Cauchy F) (CG : RelationalTail.Cauchy G)
    (Budget : (2*(2*j))*(B+B)+1≤e) :
    Close j F G :=
  close E J (Tree.leaf C) SX SY XY W CF CG Budget

/-- The whole-chart scalar bound is selected before the endpoints, and
    applies even when either represented endpoint is on the boundary. -/
theorem namedBox (a b : Value) :
    ∃ B : Int, 0<B ∧ ∀ X Y : CutHost.Point, ClosureTag.Inside a b X →
      ClosureTag.Inside a b Y → EndBound B (RealGrid.guess X) (RealGrid.guess Y) := by
  let J := SignedOrderCore.positive 0
  let a' := GaugeBalls.low a 1 J
  let b' := GaugeBalls.high b 1 J
  have AL : CutAudit.lt a' a := IntrinsicDirectedAnchor.anchor_left a
  have BU : CutAudit.lt b b' := (GaugeBalls.interval J).mpr
    (CanonicalSecant.same_near J (show Same b b from rfl)) |>.2
  obtain ⟨B,B0,G⟩ := CubicTiltFTC.major a' b'
  refine ⟨B,B0,fun X Y HX HY => ?_⟩
  obtain ⟨x0,X0⟩ := RealGrid.left (HX.1 a' AL)
  obtain ⟨x1,X1⟩ := RealGrid.right (HX.2 b' BU)
  obtain ⟨y0,Y0⟩ := RealGrid.left (HY.1 a' AL)
  obtain ⟨y1,Y1⟩ := RealGrid.right (HY.2 b' BU)
  let n := max (max x0 x1) (max y0 y1)
  have X0N := Nat.le_trans (Nat.le_max_left x0 x1) (Nat.le_max_left (max x0 x1) (max y0 y1))
  have X1N := Nat.le_trans (Nat.le_max_right x0 x1) (Nat.le_max_left (max x0 x1) (max y0 y1))
  have Y0N := Nat.le_trans (Nat.le_max_left y0 y1) (Nat.le_max_right (max x0 x1) (max y0 y1))
  have Y1N := Nat.le_trans (Nat.le_max_right y0 y1) (Nat.le_max_right (max x0 x1) (max y0 y1))
  exact ⟨n,fun x X => G x ⟨Int.le_of_lt (X0 x (lower_cutoff X0N X)),Int.le_of_lt (X1 x (lower_cutoff X1N X))⟩,
    fun y Y => G y ⟨Int.le_of_lt (Y0 y (lower_cutoff Y0N Y)),Int.le_of_lt (Y1 y (lower_cutoff Y1N Y))⟩⟩

#print axioms closeCell
#print axioms namedBox
#print axioms close
#print axioms cofinalNear
#print axioms cellAbs
#print axioms ofOrdinates
#print axioms ofRate
#print axioms telescopeTree
#print axioms cofinal
end CoefficientPole.WeightedReal0420
