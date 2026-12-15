import TypedComputedController1945
import ComputablePositiveGuard1945
import MasonRawExclusive1940
set_option autoImplicit false
namespace CoefficientPole.ExecutableRawDecision
open ModulusZone (Value)
open WindowSlope (le)
open RationalProgram (Form Tree eval verify need Away)
open AdjacentSplice (Same)
open MovingWindow (atom)
open StepMesh (Grid)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read E)
open FixedScaleGuardScan (test)
open SingleGridDecision (relax)
open SignedOrderCore
open PoleFixture (In)
open ExecutableLeafScan (crossing)

inductive Result where
  | guard (k : Int) (tree : Tree)
  | zero (x : Value)
  | bracket (x y : Value)

def Cert (p : Row) (a b : Value) : Result → Prop
  | .guard k tree =>
    verify a b tree (.recip k (QuotientPacket.expression (MasonGuardPacket.coefficients p)))=true
  | .zero x => In a b x ∧ (read p x).v=0
  | .bracket _ _ => MasonGridRoot.BoundedRoot a b (read p)

private theorem recode {p : Row} (B : Basis p.num) (x : Value) :
    Same (eval (FiniteSquarefreeDecision.form B) x) (read (support B) x) := by
  unfold FiniteSquarefreeDecision.form
  rw [QuotientPacket.expression_eval]
  change Same (E x (support B).num) (read (support B) x)
  have h : (support B).den = 1 := rfl
  simp [MasonGuardRational.read,Same,RealLinear.mul,h]

def live {p : Row} (B : Basis p.num) (a b : Value) (ab : le a b) :
    {r : Result // Cert p a b r} := by
  let f := FiniteSquarefreeDecision.form B
  have F : RationalProgram.Safe a b f := QuotientPacket.safe ((support B).num.map atom)
  by_cases A : (eval f a).v=0
  · exact ⟨.zero a,⟨refl _,ab⟩,(MasonSupportZero.exactZero B a).mp ((MasonSupportZero.zeroRecode (recode B a)).mp A)⟩
  by_cases D : (eval f b).v=0
  · exact ⟨.zero b,⟨ab,refl _⟩,(MasonSupportZero.exactZero B b).mp ((MasonSupportZero.zeroRecode (recode B b)).mp D)⟩
  let k := MarginScaleTransfer.endpoint_scale (eval f a) (eval f b)
  let n := ComputedGuardBudget.compute B a b k
  have M := MarginScaleTransfer.endpoint_pair (eval f a) (eval f b) A D
  have X := ExplicitSupportExpose.exposes B M.1 M.2.1 M.2.2
  have pn : 0<n := X.1
  let g := ExecutableStepMesh.build (max (need a b f (2*n)) (need a b f n)) a b ab
  let w := relax (RationalProgram.modulus F (mulPos (positive 1) pn)).1 (Int.le_max_left _ _) g
  let v := relax (RationalProgram.modulus F pn).1 (Int.le_max_right _ _) g
  by_cases H : test f n w = true
  · let G := ComputablePositiveGuard.emitAutomatic B ab (mulPos (positive 1) pn)
      (fun x I=> SquarefreeGuardTransfer.same_away (mulPos (positive 1) pn)
        (recode B x) (FixedScaleGuardScan.accept F pn w H x I))
    have V := G.checks
    change verify a b G.mesh (RationalProgram.widen (ComputablePositiveGuard.reciprocal B a b (2*n)))=true at V
    unfold ComputablePositiveGuard.reciprocal ComputablePositiveGuard.denominatorForm at V
    rw [RationalProgram.widen,
      QuotientPacket.widen_expression] at V
    exact ⟨.guard _ G.mesh,V⟩
  · have fail : test f n w=false := by cases E : test f n w <;> simp [E] at H ⊢
    cases J : ExecutableLeafScan.find f v with
    | none =>
      exfalso
      obtain ⟨t,_,I,R⟩ := FixedScaleGuardScan.reject w fail
      obtain ⟨u,U⟩ := ExecutableLeafScan.complete v (X.2 t I R v)
      change ExecutableLeafScan.find f v = some u at U
      rw [J] at U
      cases U
    | some hit =>
      have S := ExecutableLeafScan.sound v J
      cases hit with
      | zero x =>
        exact ⟨.zero x,S.1,(MasonSupportZero.exactZero B x).mp ((MasonSupportZero.zeroRecode (recode B x)).mp S.2)⟩
      | cross x y =>
        refine ⟨.bracket x y,?_⟩
        have S' : RationalProgram.Safe x y f := QuotientPacket.safe ((support B).num.map atom)
        have T : MasonGridRoot.BoundedRoot x y (eval f) := by
          rcases S.2.2.2 with A'|D'
          · exact MasonGridRoot.increasing S' S.2.2.1 (weak A'.1) (weak A'.2)
          · exact MasonGridRoot.decreasing S' S.2.2.1 (weak D'.1) (weak D'.2)
        obtain ⟨F,C,W,Z⟩ := T
        have V (z : Value) (Z : RelationalTail.Late F 0 z) : WindowOscillation.InWindow z a b :=
          ⟨Spike.Stack.transV S.1.1 (W z Z).1, Spike.Stack.transV (W z Z).2 S.2.1.2⟩
        exact ⟨F,C,V,(MasonRepresentedZero.sameCut B ⟨0,V⟩).mp (MasonGridRoot.recodeZero (recode B) Z)⟩

def run (p : Row) (a b : Value) (ab : le a b) : {r : Result // Cert p a b r} :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ E => ⟨.zero a,⟨refl _,ab⟩,MasonBasisCoverage.allZeroReads p E a⟩
  | .nonzero _ _ B _ => live B a b ab

#print axioms live
#print axioms run
end CoefficientPole.ExecutableRawDecision
