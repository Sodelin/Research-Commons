import ReciprocalScale0335
import LogPositivity0335
import CompletedAffineMeshScaleRecode0300
set_option autoImplicit false
namespace CoefficientPole.LogReciprocity0350
open ModulusZone (Value)
open RationalDensity (Graph)
open RelationalTail (Family Late Supply Cauchy)
open CutAudit (lt)
open WindowSlope (le)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open RationalProgram (inv)
open AdjacentSplice (Same same_trans)
open OrientedCut (reverse neg)
open OrdinaryTag (Sum ordinary)
open LogPositivity0335 (interval)
open PolynomialAffineCompiler (affine)

theorem retarget {G : Graph} {k : Int} {a b x y w : Value}
    (T : Sum G k x y w) (A : Same x a) (B : Same y b) :
    ∃ v, Sum G k a b v ∧ Same w v := by
  induction T generalizing a b with
  | @leaf x y t v XY Fine XT TY Tag =>
    have AB := GaugeReplay.carryLt A B XY
    have AT := GaugeReplay.carryLe A rfl XT
    have TB := GaugeReplay.carryLe rfl B TY
    exact ⟨_,.leaf AB (fun E => Fine (GaugeReplay.carrySep A.symm B.symm E)) AT TB Tag,
      GaugeReplay.carryArea A B rfl⟩
  | join U V L R =>
    obtain ⟨u,A',AU⟩ := L A rfl
    obtain ⟨v,B',BV⟩ := R rfl B
    exact ⟨_,.join A' B',GaugeReplay.carryAdd AU BV⟩

theorem scale {a b A B c : Value} (C : 0<c.v) (P : 0<A.v) (AB : lt A B)
    (L : Same (affine (atom 0) c a) A) (R : Same (affine (atom 0) c b) B) :
    Agree (interval a b) (interval A B) := by
  obtain ⟨S,T⟩ := ReciprocalIntegrable0335.ready P AB
  apply (CompletedAffineMeshScaleRecode0300.fromDelayedUnscaled S T ?_).2
  intro n
  obtain ⟨i,I⟩ := AffineTaggedTransport.matching_pos (H:=ReciprocalIntegrable0335.graph)
    (G:=ReciprocalIntegrable0335.graph) (x:=a) (y:=b) (ReciprocalScale0335.matchForward c C) C n
  refine ⟨i,fun w W => ?_⟩
  obtain ⟨_,⟨j,J,T⟩,E⟩ := I w W
  obtain ⟨v,V,H⟩ := retarget T L R
  exact ⟨v,⟨j,J,V⟩,same_trans E H⟩

private theorem flipComparison {x : Value} (X : 0<x.v) :
    (lt (atom 1) x ↔ lt (inv x) (atom 1)) ∧ (lt x (atom 1) ↔ lt (atom 1) (inv x)) := by
  rw [ReciprocalOrder0330.invPos X]
  change ((1:Int)*x.d < x.v*1 ↔ x.d*1 < 1*x.v) ∧
    (x.v*1 < 1*x.d ↔ 1*x.v < x.d*1)
  simp

private theorem affineOne (c : Value) : Same (affine (atom 0) c (atom 1)) c := by
  rw [affine,Spike.Stack.ze]
  simp [Same,RealLinear.mul,atom]

private theorem affineRecip (x : Value) (X : 0<x.v) :
    Same (affine (atom 0) (inv x) x) (atom 1) := by
  rw [affine,Spike.Stack.ze,ReciprocalOrder0330.invPos X]
  simp [Same,RealLinear.mul,atom,Int.mul_comm]

/-- Rescale [1,x] by 1/x to obtain the *positive* contribution on
    [1/x,1]. Both endpoints are allowed noncanonical representations. -/
theorem upperReciprocal {x : Value} (X : 0<x.v) (H : lt (atom 1) x) :
    Agree (interval (atom 1) x) (interval (inv x) (atom 1)) :=
  scale (ReciprocalOrder0330.invPositive X) (ReciprocalOrder0330.invPositive X)
    ((flipComparison X).1.mp H) (affineOne _) (affineRecip x X)

def log (x : Value) : Family :=
  if lt (atom 1) x then interval (atom 1) x else
    if lt x (atom 1) then reverse (interval x (atom 1)) else constant (atom 0)

theorem above {x : Value} (X : lt (atom 1) x) : log x = interval (atom 1) x := if_pos X

theorem below {x : Value} (X : lt x (atom 1)) : log x = reverse (interval x (atom 1)) := by
  unfold log
  have N : ¬lt (atom 1) x := fun T => Int.not_le_of_gt X (SignedOrderCore.weak T)
  rw [if_neg N,if_pos X]

theorem one {x : Value} (H : Same x (atom 1)) : log x = constant (atom 0) := by
  unfold log
  have U : le x (atom 1) := GaugeReplay.carryLe H.symm rfl (SignedOrderCore.refl _)
  have L : le (atom 1) x := GaugeReplay.carryLe rfl H.symm (SignedOrderCore.refl _)
  have NU : ¬lt (atom 1) x := fun J => Int.not_le_of_gt J U
  have NL : ¬lt x (atom 1) := fun J => Int.not_le_of_gt J L
  rw [if_neg NU,if_neg NL]

private theorem reverseAgree {F G : Family} (E : Agree F G) :
    Agree (reverse F) (reverse G) := by
  constructor <;> intro k K
  · obtain ⟨n,N⟩ := E.2 k K
    refine ⟨n,fun x y X Y => ?_⟩
    obtain ⟨a,A,rfl⟩ := OrientedCut.late.mp X
    obtain ⟨b,B,rfl⟩ := OrientedCut.late.mp Y
    exact fun S => N b a B A (OrientedCut.reflected.mp S)
  · obtain ⟨n,N⟩ := E.1 k K
    refine ⟨n,fun y x Y X => ?_⟩
    obtain ⟨a,A,rfl⟩ := OrientedCut.late.mp X
    obtain ⟨b,B,rfl⟩ := OrientedCut.late.mp Y
    exact fun S => N a b A B (OrientedCut.reflected.mp S)

private theorem zeroReady : Supply (constant (atom 0)) ∧ Cauchy (constant (atom 0)) :=
  let C := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  ⟨C.1,C.2.1⟩

theorem reverseTwice (F : Family) : reverse (reverse F)=F := by
  funext n v
  apply propext
  constructor
  · rintro ⟨_,⟨y,Y,rfl⟩,rfl⟩
    rwa [OrientedCut.involution]
  · intro V
    exact ⟨neg v,⟨v,V,rfl⟩,(OrientedCut.involution v).symm⟩

theorem reverseZero : reverse (constant (atom 0)) = constant (atom 0) := by
  funext n z
  apply propext
  change (∃ y, y=atom 0 ∧ z=neg y) ↔ z=atom 0
  constructor
  · rintro ⟨_,rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨atom 0,rfl,rfl⟩

theorem ready {x : Value} (X : 0<x.v) : Supply (log x) ∧ Cauchy (log x) := by
  by_cases H : lt (atom 1) x
  · rw [above H]
    exact ReciprocalIntegrable0335.ready (by decide) H
  by_cases K : lt x (atom 1)
  · rw [below K]
    have R := ReciprocalIntegrable0335.ready X K
    exact ⟨OrientedCut.supply R.1,OrientedCut.cauchy R.2⟩
  have E : Same x (atom 1) := Int.le_antisymm (Int.le_of_not_gt H) (Int.le_of_not_gt K)
  rw [one E]
  exact zeroReady

theorem reciprocal {x : Value} (X : 0<x.v) : Agree (log (inv x)) (reverse (log x)) := by
  by_cases H : lt (atom 1) x
  · rw [above H,below ((flipComparison X).1.mp H)]
    have E := upperReciprocal X H
    exact reverseAgree ⟨E.2,E.1⟩
  by_cases K : lt x (atom 1)
  · have I := (flipComparison X).2.mp K
    have IP := ReciprocalOrder0330.invPositive X
    have E := upperReciprocal IP I
    rw [ReciprocalOrder0330.involution X] at E
    rw [above I,below K,reverseTwice]
    exact E
  have E : Same x (atom 1) := Int.le_antisymm (Int.le_of_not_gt H) (Int.le_of_not_gt K)
  have I : Same (inv x) (atom 1) := WindowPacket.inv_same E
  rw [one E,one I,reverseZero]
  exact ⟨zeroReady.2,zeroReady.2⟩

#print axioms retarget
#print axioms scale
#print axioms upperReciprocal
#print axioms ready
#print axioms reciprocal
end CoefficientPole.LogReciprocity0350

