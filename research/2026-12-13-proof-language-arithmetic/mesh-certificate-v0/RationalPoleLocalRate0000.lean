import BoundedPoleError0000
import RemovableLocalGuard2335
set_option autoImplicit false
namespace CoefficientPole.RationalPoleLocalRate0000
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MovingWindow (atom Near)
open RationalProgram (Away)
open FiniteHornerModulus (eval)
open NamedGraph (constant)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open RationalShiftFactor0000 (order quotient)

private theorem constantIn {a b x : Value} (C : Center a b (constant x)) : InWindow x a b := by
  constructor
  · apply SignedOrderCore.order
    intro H
    obtain ⟨k,K,n,N⟩ := C.2.2.1 x H
    have V := RelationalTail.pos K (N x ⟨n,Nat.le_refl _,rfl⟩)
    exact Int.lt_irrefl _ V
  · apply SignedOrderCore.order
    intro H
    obtain ⟨k,K,n,N⟩ := C.2.2.2 x H
    have V := RelationalTail.pos K (N x ⟨n,Nat.le_refl _,rfl⟩)
    exact Int.lt_irrefl _ V

private theorem toNear {j : Int} {x y : Value} (C : MetricChart.Close j (constant x) (constant y)) :
    Near j x y := by
  obtain ⟨n,N⟩ := C
  exact N x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩

/-- A finite Horner row whose origin is not zero supplies its own
    local reciprocal guard. No guard is a premise here. -/
theorem autoGuard (bs : List Value) (A : (eval (atom 0) bs).v≠0) :
    ∃ a b k, CutAudit.lt a b ∧ InWindow (atom 0) a b ∧ 0<k ∧
      ∀ h, InWindow h a b → Away k (eval h bs) := by
  let l := atom (-1)
  let u := atom 1
  have AB : CutAudit.lt l u := by change (-1:Int)<1; decide
  have Z : InWindow (atom 0) l u := ⟨by change (-1:Int)≤0; decide,by change (0:Int)≤1; decide⟩
  let k := (eval (atom 0) bs).d
  have K : 0<k := (eval (atom 0) bs).pos
  have D : Away k (eval (atom 0) bs) := by
    apply (SquarefreeGuardTransfer.away_mag K).mpr
    have I : 1≤SquarefreeGuardTransfer.mag (eval (atom 0) bs).v :=
      Int.ofNat_le.mpr (Int.natAbs_pos.mpr A)
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left I (Int.le_of_lt K)
  let F := QuotientPacket.expression bs
  have J : 0<2*k := Int.mul_pos (by decide) K
  have W : RationalProgram.Safe l u F := QuotientPacket.safe bs
  obtain ⟨M,T⟩ := RationalProgram.modulus W J
  have C := BernsteinLocalMargin2140.rationalCenter Z
  obtain ⟨a,b,LA,_,BU,S,CC,_,_,N⟩ := RemovableLocalGuard2335.relativeChart
    (SignedOrderCore.weak AB) C M
  refine ⟨a,b,2*k,S AB,constantIn CC,J,?_⟩
  intro h H
  have I : InWindow h l u := ⟨Spike.Stack.transV LA H.1,Spike.Stack.transV H.2 BU⟩
  have E := T (atom 0) h Z I (toNear (N h H))
  unfold F at E
  rw [QuotientPacket.expression_eval,QuotientPacket.expression_eval] at E
  rcases (BernsteinLocalMargin2140.zeroSep k _).mpr D with D|D
  · exact (BernsteinLocalMargin2140.zeroSep (2*k) _).mp
      (.inl ((RelationalTail.split D (eval h bs)).resolve_right E.2))
  · exact (BernsteinLocalMargin2140.zeroSep (2*k) _).mp
      (.inr ((RelationalTail.split D (eval h bs)).resolve_left E.1))

open SquarefreeGuardTransfer (mag)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalProgram (inv)
open MasonGuardRational (read)
open RationalShiftFactor0000 (shifted power)

theorem autoRationalError (p q : Row) (r : Value) (n : Nat) (N : order q r=some n) :
    ∃ a b L, CutAudit.lt a b ∧ InWindow (atom 0) a b ∧ 0<L ∧
      ∀ h, InWindow h a b → (read q (add r h)).v≠0 →
      let E := add (RealLinear.mul (power h n) (RealLinear.mul (read p (add r h)) (inv (read q (add r h)))))
        (neg (QuotientPacket.val (shifted p r) (quotient q r n) (atom 0)))
      mag E.v*h.d≤L*mag h.v*E.d := by
  obtain ⟨a,b,k,W,Z,K,G⟩ := autoGuard (quotient q r n) (RationalShiftFactor0000.origin_nonzero q r n N)
  obtain ⟨L,P,E⟩ := BoundedPoleError0000.checkedRationalError p q r n N K G Z
  exact ⟨a,b,L,W,Z,P,E⟩

theorem leadingNonzero (p q : Row) (r : Value) (n : Nat) (N : order q r=some n)
    (P : (read p r).v≠0) :
    (QuotientPacket.val (shifted p r) (quotient q r n) (atom 0)).v≠0 := by
  let v := eval (atom 0) (quotient q r n)
  have V : v.v≠0 := RationalShiftFactor0000.origin_nonzero q r n N
  have A : (inv v).v≠0 := by
    intro E
    have H := (ReducedPoleGrowth2330.inverseFields v V).2
    rw [E] at H
    exact Int.ne_of_gt v.pos H.symm
  have T := AdjacentSplice.same_trans
    (HornerRecentering1130.at_center r (MasonGuardPacket.coefficients p))
    (MasonGuardPacket.readPacket p r)
  exact Int.mul_ne_zero (fun E => P ((MasonSupportZero.zeroRecode T).mp E)) A

theorem allLiveCenters (p q : Row) (Q : IntegerPseudoEuclid.Live q.num) (r : Value) :
    ∃ n a b L, order q r=some n ∧ CutAudit.lt a b ∧ InWindow (atom 0) a b ∧ 0<L ∧
      ((read p r).v≠0 → (QuotientPacket.val (shifted p r) (quotient q r n) (atom 0)).v≠0) ∧
      ∀ h, InWindow h a b → (read q (add r h)).v≠0 →
      let E := add (RealLinear.mul (power h n) (RealLinear.mul (read p (add r h)) (inv (read q (add r h)))))
        (neg (QuotientPacket.val (shifted p r) (quotient q r n) (atom 0)))
      mag E.v*h.d≤L*mag h.v*E.d := by
  obtain ⟨n,N⟩ := RationalShiftFactor0000.complete q Q r
  obtain ⟨a,b,L,W,Z,P,E⟩ := autoRationalError p q r n N
  exact ⟨n,a,b,L,N,W,Z,P,leadingNonzero p q r n N,E⟩

#print axioms leadingNonzero
#print axioms allLiveCenters
#print axioms autoGuard
#print axioms autoRationalError
end CoefficientPole.RationalPoleLocalRate0000
