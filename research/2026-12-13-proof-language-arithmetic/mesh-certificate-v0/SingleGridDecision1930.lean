import GridRootOutcome1925
import MasonRootFiber1925
import SupportScanBridge1920
set_option autoImplicit false
namespace CoefficientPole.SingleGridDecision
open ModulusZone (Value)
open WindowSlope (le)
open RelationalTail (Sep)
open StepMesh (Grid)
open PoleFixture (In)
open SignedOrderCore PairArithmetic
open RationalProgram (Form eval need Away verify Tree)
open FixedScaleGuardScan (test)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardPacket (coefficients readPacket)
open SupportScanBridge1920 (supportForm)

def relax {k m : Int} (pos : 0<k) (km : k≤m) : {a b : Value} → Grid m a b → Grid k a b
  | _,_,.leaf o noSep =>
    .leaf o (fun sep=>noSep (tri sep (rightScale ((gap _ _).mp (RelationalTail.pos pos sep)) km)))
  | _,_,.join l r => .join (relax pos km l) (relax pos km r)

theorem sample_relax {k m : Int} (pos : 0<k) (km : k≤m) {a b : Value} (g : Grid m a b) :
    FixedScaleGuardScan.sample (relax pos km g)=FixedScaleGuardScan.sample g := by
  induction g with
  | leaf _ _ => rfl
  | join l r L R =>
    change FixedScaleGuardScan.sample (relax pos km l) ++ FixedScaleGuardScan.sample (relax pos km r) =
      FixedScaleGuardScan.sample l ++ FixedScaleGuardScan.sample r
    rw [L,R]

/-- One mesh services both tests. The explicit remaining premise is that
    a rejected magnitude sample yields two quantitatively separated signs. -/
theorem decide_on_grid {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    {n k : Int} (pn : 0<n) (pk : 0<k)
    (expose : ∀ t, In a b t → ¬Away n (eval (supportForm B) t) →
      ∃ x y, In a b x ∧ In a b y ∧
        (eval (supportForm B) x).d ≤ k*(-(eval (supportForm B) x).v) ∧
        (eval (supportForm B) y).d ≤ k*(eval (supportForm B) y).v) :
    (∃ (n : Int) (s : Tree), verify a b s (.recip n (QuotientPacket.expression (coefficients p)))=true) ∨
      (∃ x, In a b x ∧ (eval (QuotientPacket.expression (coefficients p)) x).v=0) ∨
      GridRootOutcome.Root (supportForm B) := by
  let f := supportForm B
  have F : RationalProgram.Safe a b f := QuotientPacket.safe (coefficients (support B))
  let m := need a b f (2*n)
  let j := need a b f k
  have pm : 0<m := (RationalProgram.modulus F (mulPos (positive 1) pn)).1
  have pj : 0<j := (RationalProgram.modulus F pk).1
  obtain ⟨g⟩ := StepMesh.supply ab (max m j)
  let A := relax pm (Int.le_max_left m j) g
  let S := relax pj (Int.le_max_right m j) g
  cases H : test f n A
  · obtain ⟨t,_,I,N⟩ := FixedScaleGuardScan.reject A H
    obtain ⟨x,y,X,Y,nx,py⟩ := expose t I N
    have E := GeneratedGridSigns.bracket_or_zero F pk S X Y nx py
    rcases GridRootOutcome.outcome F S E with ⟨z,Z,zero⟩|root
    · apply Or.inr
      apply Or.inl
      refine ⟨z,Z,?_⟩
      rw [QuotientPacket.expression_eval]
      change (eval (QuotientPacket.expression (coefficients (support B))) z).v=0 at zero
      rw [QuotientPacket.expression_eval] at zero
      exact (MasonSupportZero.exactZeroAliases B (readPacket (support B) z) (readPacket p z)).mp zero
    exact .inr (.inr root)
  exact .inl (SupportScanBridge1920.sound B ab pn A H)

/-- Direct consumer for an analytic lemma that produces a leaf event
    from an exact low-magnitude sample. The two tests reuse one mesh. -/
theorem decide_with_event {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    {n k : Int} (pn : 0<n) (pk : 0<k)
    (expose : ∀ (g : Grid (need a b (supportForm B) k) a b) t,
       In a b t → ¬Away n (eval (supportForm B) t) →
       GeneratedGridSigns.leafEvent (supportForm B) g) :
    (∃ (n : Int) (s : Tree), verify a b s (.recip n (QuotientPacket.expression (coefficients p)))=true) ∨
      (∃ x, In a b x ∧ (eval (QuotientPacket.expression (coefficients p)) x).v=0) ∨
      GridRootOutcome.Root (supportForm B) := by
  let f := supportForm B
  have F : RationalProgram.Safe a b f := QuotientPacket.safe (coefficients (support B))
  let m := need a b f (2*n)
  let j := need a b f k
  have pm : 0<m := (RationalProgram.modulus F (mulPos (positive 1) pn)).1
  have pj : 0<j := (RationalProgram.modulus F pk).1
  obtain ⟨g⟩ := StepMesh.supply ab (max m j)
  let A := relax pm (Int.le_max_left m j) g
  let S := relax pj (Int.le_max_right m j) g
  cases H : test f n A
  · obtain ⟨t,_,I,N⟩ := FixedScaleGuardScan.reject A H
    have E := expose S t I N
    rcases GridRootOutcome.outcome F S E with ⟨z,Z,zero⟩|root
    · apply Or.inr
      apply Or.inl
      refine ⟨z,Z,?_⟩
      rw [QuotientPacket.expression_eval]
      change (eval (QuotientPacket.expression (coefficients (support B))) z).v=0 at zero
      rw [QuotientPacket.expression_eval] at zero
      exact (MasonSupportZero.exactZeroAliases B (readPacket (support B) z) (readPacket p z)).mp zero
    exact .inr (.inr root)
  exact .inl (SupportScanBridge1920.sound B ab pn A H)

#print axioms decide_with_event
#print axioms sample_relax
#print axioms decide_on_grid
end CoefficientPole.SingleGridDecision
