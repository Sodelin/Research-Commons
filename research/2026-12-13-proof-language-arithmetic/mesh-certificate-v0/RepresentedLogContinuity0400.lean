import CompletedSignedLogBracket0400
set_option autoImplicit false
namespace CoefficientPole.RepresentedLogContinuity0400
open ModulusZone (Value)
open CutHost (Point)
open CutAudit (lt)
open ClosureTag (Inside)
open RelationalTail (Family Late lower_cutoff)
open MovingWindow (Near atom)
open NamedGraph (Agree constant)
open MetricChart (Close)
open ReciprocalIntegrable0335 (graph integrable)
open IntrinsicDirectedAnchor (intrinsic)
open EndpointMotion (add)
open PiecewiseMesh (pair)
open RealWindow (Span)

private theorem double {j : Int} (J : 0<j) : 0<2*j :=
  Int.mul_pos (show (0:Int)<2 by decide) J

/-- Exact physical modulus for a represented increment of the logarithm.
    Endpoint names and the integral value's name remain independent. -/
theorem incrementNear {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y) {p q : Value}
    (P : X.L p) (Q : Y.U q) {j : Int} (J : 0<j) (N : Near (j*a.d) p q) :
    ∃ k : Nat, ∀ w, Late (intrinsic graph HX HY) k w → Near j (atom 0) w := by
  let r := GaugeLedger.unit J
  have U := RepresentedLogBracket0340.upperCut A AB HX HY S P Q
    (RepresentedLogEndpoint0345.precisionCap (r:=r) A (show (0:Int)<1 by decide) N)
  have L := (RepresentedLogBracket0340.intrinsicBounds A AB HX HY S P Q).1
  obtain ⟨n,N0⟩ := L j J
  obtain ⟨t,T,m,M⟩ := U
  refine ⟨max n m,fun w W => ⟨?_,N0 (atom 0) w ⟨n,Nat.le_refl _,rfl⟩
    (lower_cutoff (Nat.le_max_left ..) W)⟩⟩
  intro Bad
  have Strict := RelationalTail.pos T (M w (lower_cutoff (Nat.le_max_right ..) W))
  change w.v*j < (1:Int)*w.d at Strict
  simp only [Int.one_mul] at Strict
  change (1:Int)*w.d ≤ j*(w.v*1-0*w.d) at Bad
  simp only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero] at Bad
  exact Int.not_le_of_gt Strict (by simpa only [Int.mul_comm] using Bad)

private theorem nearSum {j : Int} {x y : Value} (N : Near j (atom 0) y) : Near j x (add x y) := by
  have E1 := FamilyFTC.shiftSep (atom 0) y x j
  have E2 := FamilyFTC.shiftSep y (atom 0) x j
  rw [Spike.Stack.ze,Spike.Stack.symV y x] at E1 E2
  exact ⟨fun T => N.1 (E1.mp T),fun T => N.2 (E2.mp T)⟩

theorem namedClose {a b : Value} {O X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y) (S : Span a b X Y)
    {p q : Value} (P : X.L p) (Q : Y.U q) {j : Int} (J : 0<j)
    (N : Near ((2*(2*j))*a.d) p q) :
    Close j (intrinsic graph HO HX) (intrinsic graph HO HY) := by
  let F := intrinsic graph HO HX
  let D := intrinsic graph HX HY
  let G := intrinsic graph HO HY
  have I := integrable A AB
  have RF := LogSeamCuts0345.ready I HO HX
  have RD := LogSeamCuts0345.ready I HX HY
  have J2 := double J
  have J4 := double J2
  have E : Close (2*j) (pair F D) G :=
    NamedContinuity.close_of_agree (IntrinsicDirectedAnchor.intrinsic_cocycle I HO HX HY) J2
  obtain ⟨n,K⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨RF.2,RF.2⟩) J4
  obtain ⟨m,M⟩ := incrementNear A AB HX HY S P Q J4 N
  have C : Close (2*j) F (pair F D) := by
    refine ⟨max n m,?_⟩
    rintro x _ X ⟨i,I,u,v,U,V,rfl⟩
    have NU := Nat.le_trans (Nat.le_max_left n m) I
    have NV := Nat.le_trans (Nat.le_max_right n m) I
    exact TubeAtlas.near_join (K x u (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff NU U))
      (nearSum (M v (lower_cutoff NV V)))
  exact NamedContinuity.join (PiecewiseMesh.supply.mpr ⟨RF.1,RD.1⟩) C E

#print axioms incrementNear
#print axioms namedClose
end CoefficientPole.RepresentedLogContinuity0400
