import TypedGridController1945
import ExecutableStepMesh1945
set_option autoImplicit false
namespace CoefficientPole.TypedComputedController
open ModulusZone (Value)
open WindowSlope (le)
open SignedOrderCore
open RationalProgram (eval need)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read E)
open AdjacentSplice (Same)
open MovingWindow (atom)
open TypedGridController (Result Cert computed)

private theorem recode {p : Row} (B : Basis p.num) (x : Value) :
    Same (eval (FiniteSquarefreeDecision.form B) x) (read (support B) x) := by
  unfold FiniteSquarefreeDecision.form
  rw [QuotientPacket.expression_eval]
  change Same (E x (support B).num) (read (support B) x)
  have h : (support B).den = 1 := rfl
  simp [MasonGuardRational.read,Same,RealLinear.mul,h]

def run {p : Row} (B : Basis p.num) (a b : Value) (ab : le a b) :
    {r : Result // Cert B a b r} :=
  let f := FiniteSquarefreeDecision.form B
  if A : (eval f a).v=0 then
    ⟨.zero a,⟨refl _,ab⟩,(MasonSupportZero.exactZero B a).mp ((MasonSupportZero.zeroRecode (recode B a)).mp A)⟩
  else if D : (eval f b).v=0 then
    ⟨.zero b,⟨ab,refl _⟩,(MasonSupportZero.exactZero B b).mp ((MasonSupportZero.zeroRecode (recode B b)).mp D)⟩
  else
    let k := MarginScaleTransfer.endpoint_scale (eval f a) (eval f b)
    let n := ComputedGuardBudget.compute B a b k
    let g := ExecutableStepMesh.build (max (need a b f (2*n)) (need a b f n)) a b ab
    have M := MarginScaleTransfer.endpoint_pair (eval f a) (eval f b) A D
    computed B ab M.1 M.2.1 M.2.2 g

theorem certified {p : Row} (B : Basis p.num) {a b : Value} {r : Result}
    (H : Cert B a b r) : GuardRootDichotomy.Guard p a b ∨ MasonGridRoot.BoundedRoot a b (read p) := by
  cases r with
  | guard => exact .inl H
  | zero x => exact .inr (GuardRootExclusive.rational_is_represented H.1 H.2)
  | bracket x y =>
    let f := FiniteSquarefreeDecision.form B
    have S : RationalProgram.Safe x y f := QuotientPacket.safe ((support B).num.map atom)
    have T : MasonGridRoot.BoundedRoot x y (eval f) := by
      rcases H.2.2.2 with A|D
      · exact MasonGridRoot.increasing S H.2.2.1 (weak A.1) (weak A.2)
      · exact MasonGridRoot.decreasing S H.2.2.1 (weak D.1) (weak D.2)
    obtain ⟨F,C,W,Z⟩ := T
    have U (z : Value) (Z : RelationalTail.Late F 0 z) : WindowOscillation.InWindow z a b := ⟨Spike.Stack.transV H.1.1 (W z Z).1, Spike.Stack.transV (W z Z).2 H.2.1.2⟩
    exact .inr ⟨F,C,U,(MasonRepresentedZero.sameCut B ⟨0,U⟩).mp
      (MasonGridRoot.recodeZero (recode B) Z)⟩

#print axioms run
#print axioms certified
end CoefficientPole.TypedComputedController
