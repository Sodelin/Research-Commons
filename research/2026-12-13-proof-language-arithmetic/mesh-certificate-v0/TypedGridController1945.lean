import ExplicitSupportExpose1940
import ExecutableLeafScan1940
import GuardRootDichotomy1940
set_option autoImplicit false
namespace CoefficientPole.TypedGridController
open ModulusZone (Value)
open WindowSlope (le)
open RationalProgram (Form eval Safe Away need)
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
open MasonGridRoot (BoundedRoot)

inductive Result where
  | guard
  | zero (x : Value)
  | bracket (x y : Value)

def Cert {p : Row} (B : Basis p.num) (a b : Value) : Result → Prop
  | .guard => GuardRootDichotomy.Guard p a b
  | .zero x => In a b x ∧ (read p x).v=0
  | .bracket x y => In a b x ∧ In a b y ∧ le x y ∧
      crossing (FiniteSquarefreeDecision.form B) x y

private theorem recode {p : Row} (B : Basis p.num) (x : Value) :
    Same (eval (FiniteSquarefreeDecision.form B) x) (read (support B) x) := by
  unfold FiniteSquarefreeDecision.form
  rw [QuotientPacket.expression_eval]
  change Same (E x (support B).num) (read (support B) x)
  have h : (support B).den = 1 := rfl
  simp [MasonGuardRational.read,Same,RealLinear.mul,h]

def classify {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    {n : Int} (N : 0<n)
    (g : Grid (max (need a b (FiniteSquarefreeDecision.form B) (2*n))
      (need a b (FiniteSquarefreeDecision.form B) n)) a b)
    (expose : ∀ t, In a b t → ¬Away n (eval (FiniteSquarefreeDecision.form B) t) →
      ∀ G : Grid (need a b (FiniteSquarefreeDecision.form B) n) a b,
        GeneratedGridSigns.leafEvent (FiniteSquarefreeDecision.form B) G) :
    {r : Result // Cert B a b r} := by
  let f := FiniteSquarefreeDecision.form B
  have F : Safe a b f := QuotientPacket.safe ((support B).num.map atom)
  have P := (RationalProgram.modulus F (mulPos (positive 1) N)).1
  have Q := (RationalProgram.modulus F N).1
  let w := relax P (Int.le_max_left _ _) g
  let v := relax Q (Int.le_max_right _ _) g
  cases H : test f n w with
  | true =>
    exact ⟨.guard,MasonGuardBox.checkedFromSupport B B.rows.length (Nat.le_refl _) ab
      (mulPos (positive 1) N) (fun x I=> SquarefreeGuardTransfer.same_away
        (mulPos (positive 1) N) (recode B x) (FixedScaleGuardScan.accept F N w H x I))⟩
  | false =>
    cases E : ExecutableLeafScan.find f v with
    | none =>
      exfalso
      obtain ⟨t,_,I,R⟩ := FixedScaleGuardScan.reject w H
      obtain ⟨u,U⟩ := ExecutableLeafScan.complete v (expose t I R v)
      rw [E] at U
      cases U
    | some hit =>
      have S := ExecutableLeafScan.sound v E
      cases hit with
      | zero x =>
        exact ⟨.zero x,S.1,(MasonSupportZero.exactZero B x).mp ((MasonSupportZero.zeroRecode (recode B x)).mp S.2)⟩
      | cross x y => exact ⟨.bracket x y,S⟩

def computed {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    {k : Int} (K : 0<k)
    (A : Away k (eval (FiniteSquarefreeDecision.form B) a))
    (D : Away k (eval (FiniteSquarefreeDecision.form B) b))
    (g : let n := ComputedGuardBudget.compute B a b k
         Grid (max (need a b (FiniteSquarefreeDecision.form B) (2*n))
              (need a b (FiniteSquarefreeDecision.form B) n)) a b) :
    {r : Result // Cert B a b r} :=
  classify B ab (ExplicitSupportExpose.exposes B K A D).1 g (ExplicitSupportExpose.exposes B K A D).2

#print axioms classify
#print axioms computed
end CoefficientPole.TypedGridController
