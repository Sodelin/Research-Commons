import RepresentedLogContinuity0400
import SignedLogRepresented0350
import CompletedDeductiveExp0400
set_option autoImplicit false
namespace CoefficientPole.RationalLogProbe0405
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open WindowOscillation (InWindow)
open ClosureTag (Inside)
open MovingWindow (Near atom)
open RelationalTail (Late lower_cutoff)
open NamedGraph (Agree)
open MetricChart (Close)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph integrable)
open LogReciprocity0350 (log)

private theorem double {j : Int} (J : 0<j) : 0<2*j :=
  Int.mul_pos (show (0:Int)<2 by decide) J

private theorem nearSum {j : Int} {x y : Value} (N : Near j (atom 0) y) : Near j x (EndpointMotion.add x y) := by
  have E1 := FamilyFTC.shiftSep (atom 0) y x j
  have E2 := FamilyFTC.shiftSep y (atom 0) x j
  rw [Spike.Stack.ze,Spike.Stack.symV y x] at E1 E2
  exact ⟨fun T => N.1 (E1.mp T),fun T => N.2 (E2.mp T)⟩

private theorem leftIncrement {a b p q : Value} {X : Point}
    (A : 0<a.v) (AB : lt a b) (HP : Inside a b (rat p)) (HX : Inside a b X)
    (P : X.L p) (Q : X.U q) {j : Int} (J : 0<j) (N : Near (j*a.d) p q) :
    ∃ k : Nat, ∀ w, Late (intrinsic graph HP HX) k w → Near j (atom 0) w := by
  let r := GaugeLedger.unit J
  have U := RepresentedLogEndpoint0345.narrowLeft A AB HP HX P Q (r:=r) (show (0:Int)<1 by decide) N
  have L := RepresentedLogBracket0340.strictPositive A AB HP HX ⟨HP.1,CutHost.left.mpr P,HX.2⟩
  obtain ⟨t,T,m,M⟩ := U
  obtain ⟨w,W,n,N0⟩ := L
  refine ⟨max m n,fun x X => ⟨?_,fun Bad => Int.not_le_of_gt
    (RelationalTail.pos W (N0 x (lower_cutoff (Nat.le_max_right ..) X))) (Int.le_of_lt (RelationalTail.pos J Bad))⟩⟩
  intro Bad
  have Strict := RelationalTail.pos T (M x (lower_cutoff (Nat.le_max_left ..) X))
  change x.v*j < (1:Int)*x.d at Strict
  simp only [Int.one_mul] at Strict
  change (1:Int)*x.d ≤ j*(x.v*1-0*x.d) at Bad
  simp only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero] at Bad
  exact Int.not_le_of_gt Strict (by simpa only [Int.mul_comm] using Bad)

private theorem closeFromIncrement {a b : Value} {O X Y : Point}
    (I : OrdinaryFreeSeam.Integrates graph a b) (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    {j : Int} (J : 0<j)
    (N : ∃ n : Nat, ∀ w, Late (intrinsic graph HX HY) n w → Near (2*(2*j)) (atom 0) w) :
    Close j (intrinsic graph HO HX) (intrinsic graph HO HY) := by
  let F := intrinsic graph HO HX
  let D := intrinsic graph HX HY
  let G := intrinsic graph HO HY
  have RF := LogSeamCuts0345.ready I HO HX
  have RD := LogSeamCuts0345.ready I HX HY
  have J2 := double J
  have J4 := double J2
  have E : Close (2*j) (PiecewiseMesh.pair F D) G :=
    NamedContinuity.close_of_agree (IntrinsicDirectedAnchor.intrinsic_cocycle I HO HX HY) J2
  obtain ⟨n,K⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨RF.2,RF.2⟩) J4
  obtain ⟨m,M⟩ := N
  have C : Close (2*j) F (PiecewiseMesh.pair F D) := by
    refine ⟨max n m,?_⟩
    rintro x _ X ⟨i,I,u,v,U,V,rfl⟩
    have NU := Nat.le_trans (Nat.le_max_left n m) I
    have NV := Nat.le_trans (Nat.le_max_right n m) I
    exact TubeAtlas.near_join (K x u (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff NU U))
      (nearSum (M v (lower_cutoff NV V)))
  exact NamedContinuity.join (PiecewiseMesh.supply.mpr ⟨RF.1,RD.1⟩) C E

/-- Every rational point within a tight enclosing bracket is a valid log
    probe. A common rational left endpoint handles all orientations
    constructively; we never decide x<X or X<x. -/
theorem probe {a b : Value} {X : Point}
    (A : 0<a.v) (AB : lt a b) (A1 : le a (atom 1)) (B1 : le (atom 1) b)
    (HO : Inside a b (rat (atom 1))) (HX : Inside a b X) {p q x : Value}
    (AP : le a p) (QB : le q b) (P : X.L p) (Q : X.U q) (PX : lt p x) (XQ : lt x q)
    {j : Int} (J : 0<j) (N : Near ((2*(2*(2*(2*j))))*a.d) p q) :
    Close j (intrinsic graph HO HX) (log x) := by
  have I := integrable A AB
  have J2 := double J
  have J4 := double J2
  have PB := Spike.Stack.transV (Int.le_of_lt (CutAudit.separated X.core P Q)) QB
  have AX := Spike.Stack.transV AP (Int.le_of_lt PX)
  have XB := Spike.Stack.transV (Int.le_of_lt XQ) QB
  let Hp := ChartFreeDirectedFTC.inside_rat AP PB
  let Hx := ChartFreeDirectedFTC.inside_rat AX XB
  have E := SignedLogRepresented0350.agrees A AB A1 B1 AX XB HO Hx
  have R := NamedContinuity.close_of_agree (show Agree (intrinsic graph HO Hx) (log x) from ⟨E.2,E.1⟩) J2
  have C := closeFromIncrement I HO Hp HX J4
    (leftIncrement A AB Hp HX P Q (double (double J4)) N)
  have D := closeFromIncrement I HO Hp Hx J4
    (leftIncrement A AB Hp Hx PX XQ (double (double J4)) N)
  have F := NamedContinuity.join (LogSeamCuts0345.ready I HO Hp).1 (NamedContinuity.reverse C) D
  exact NamedContinuity.join (LogSeamCuts0345.ready I HO Hx).1 F R

private theorem smallBracket {a b : Value} {X : Point} (AL : X.L a) (BU : X.U b)
    {k : Int} (K : 0<k) : ∃ p q, le a p ∧ le q b ∧ X.L p ∧ X.U q ∧ Near k p q := by
  obtain ⟨x,y,X0,Y0,N⟩ := CutMesh.narrow X.core AL BU K
  have L : ∃ p, le a p ∧ X.L p ∧ le x p := by
    by_cases H : le a x
    · exact ⟨x,H,X0,Int.le_refl _⟩
    · exact ⟨a,Int.le_refl _,AL,Int.le_of_lt (Int.lt_of_not_ge H)⟩
  have U : ∃ q, X.U q ∧ le q b ∧ le q y := by
    by_cases H : le y b
    · exact ⟨y,Y0,H,Int.le_refl _⟩
    · exact ⟨b,BU,Int.le_refl _,Int.le_of_lt (Int.lt_of_not_ge H)⟩
  obtain ⟨p,P,PX,XP⟩ := L
  obtain ⟨q,QX,Q,QY⟩ := U
  exact ⟨p,q,P,Q,PX,QX,fun H => N (CutMesh.left K XP (CutMesh.right K QY H)),
    fun H => Int.not_le_of_gt (RelationalTail.pos K H) (Int.le_of_lt (CutAudit.separated X.core PX QX))⟩

theorem cofinal {a b : Value} {X : Point}
    (A : 0<a.v) (AB : lt a b) (A1 : le a (atom 1)) (B1 : le (atom 1) b)
    (HO : Inside a b (rat (atom 1))) (HX : Inside a b X)
    (AL : X.L a) (BU : X.U b) {j : Int} (J : 0<j) :
    ∃ n, ∀ x, Late (RealGrid.guess X) n x → InWindow x a b ∧
      Close j (intrinsic graph HO HX) (log x) := by
  obtain ⟨p,q,AP,QB,P,Q,N⟩ := smallBracket AL BU (Int.mul_pos (double (double (double (double J)))) a.pos)
  obtain ⟨p0,P0⟩ := RealGrid.left P
  obtain ⟨q0,Q0⟩ := RealGrid.right Q
  refine ⟨max p0 q0,fun x X => ?_⟩
  have PX := P0 x (lower_cutoff (Nat.le_max_left ..) X)
  have XQ := Q0 x (lower_cutoff (Nat.le_max_right ..) X)
  exact ⟨⟨Spike.Stack.transV AP (Int.le_of_lt PX),Spike.Stack.transV (Int.le_of_lt XQ) QB⟩,
    probe A AB A1 B1 HO HX AP QB P Q PX XQ J N⟩

theorem modulus {a b : Value} {X : Point}
    (A : 0<a.v) (AB : lt a b) (A1 : le a (atom 1)) (B1 : le (atom 1) b)
    (HO : Inside a b (rat (atom 1))) (HX : Inside a b X)
    (AL : X.L a) (BU : X.U b) {j : Int} (J : 0<j) :
    ∃ k : Int, 0<k ∧ ∀ x, Close k (RealGrid.guess X) (NamedGraph.constant x) →
      InWindow x a b ∧ Close j (intrinsic graph HO HX) (log x) := by
  obtain ⟨p,q,AP,QB,P,Q,N⟩ := smallBracket AL BU (Int.mul_pos (double (double (double (double J)))) a.pos)
  obtain ⟨i,I,n,R⟩ := RealGrid.lower P
  obtain ⟨k,K,m,S⟩ := RealGrid.upper Q
  let t := max i k
  have IT := Int.le_max_left i k
  have KT := Int.le_max_right i k
  refine ⟨t,Int.lt_of_lt_of_le I IT,fun x ⟨d,D⟩ => ?_⟩
  let w := max (max n m) d
  obtain ⟨u,U⟩ := RealGrid.supply X w
  have E := D u x (lower_cutoff (Nat.le_max_right ..) U) ⟨d,Nat.le_refl _,rfl⟩
  have LU := R u (lower_cutoff (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)) U)
  have UU := S u (lower_cutoff (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)) U)
  have PX := Int.lt_of_not_ge (fun T =>
    (FiniteModulusSum.monotone I IT E).2 (CutMesh.left I T LU))
  have XQ := Int.lt_of_not_ge (fun T =>
    (FiniteModulusSum.monotone K KT E).1 (CutMesh.right K T UU))
  exact ⟨⟨Spike.Stack.transV AP (Int.le_of_lt PX),Spike.Stack.transV (Int.le_of_lt XQ) QB⟩,
    probe A AB A1 B1 HO HX AP QB P Q PX XQ J N⟩

#print axioms modulus
#print axioms probe
#print axioms cofinal
end CoefficientPole.RationalLogProbe0405
