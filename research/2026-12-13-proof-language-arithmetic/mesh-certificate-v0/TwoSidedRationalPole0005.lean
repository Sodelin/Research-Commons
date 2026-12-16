import RationalPoleLocalRate0000
import HybridFrontierDepth2310
import RemovableLocalGuard2335
set_option autoImplicit false
namespace CoefficientPole.TwoSidedRationalPole0005
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MovingWindow (atom Near)
open RationalProgram (Away)
open FiniteHornerModulus (eval)
open NamedGraph (constant)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open RationalShiftFactor0000 (order quotient)

private theorem toNear {j : Int} {x y : Value} (C : MetricChart.Close j (constant x) (constant y)) :
    Near j x y := by
  obtain ⟨n,N⟩ := C
  exact N x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩

/-- A finite Horner row whose origin is not zero supplies its own
    local reciprocal guard. No guard is a premise here. -/
theorem interiorGuard (bs : List Value) (A : (eval (atom 0) bs).v≠0) :
    ∃ a b k, CutAudit.lt a (atom 0) ∧ CutAudit.lt (atom 0) b ∧ 0<k ∧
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
  obtain ⟨a,b,LA,_,BU,_,_,LA',UB',N⟩ := RemovableLocalGuard2335.relativeChart
    (SignedOrderCore.weak AB) C M
  have L0 : CutAudit.lt a (atom 0) := by
    rcases LA' with H|H
    · rw [H]
      change (-1:Int)<0
      decide
    · obtain ⟨i,P,n,V⟩ := H
      exact RelationalTail.pos P (V _ ⟨n,Nat.le_refl _,rfl⟩)
  have U0 : CutAudit.lt (atom 0) b := by
    rcases UB' with H|H
    · rw [H]
      change (0:Int)<1
      decide
    · obtain ⟨i,P,n,V⟩ := H
      exact RelationalTail.pos P (V _ ⟨n,Nat.le_refl _,rfl⟩)
  refine ⟨a,b,2*k,L0,U0,J,?_⟩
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

private theorem powerNonzero (h : Value) (H : h.v≠0) : ∀ n, (power h n).v≠0
  | 0 => by change (1:Int)≠0; decide
  | n+1 => Int.mul_ne_zero H (powerNonzero h H n)

theorem twoSidedError (p q : Row) (r : Value) (n : Nat) (N : order q r=some n) :
    ∃ a b L, CutAudit.lt a (atom 0) ∧ CutAudit.lt (atom 0) b ∧ 0<L ∧
      ∀ h, InWindow h a b → h.v≠0 →
      let E := add (RealLinear.mul (power h n) (RealLinear.mul (read p (add r h)) (inv (read q (add r h)))))
        (neg (QuotientPacket.val (shifted p r) (quotient q r n) (atom 0)))
      mag E.v*h.d≤L*mag h.v*E.d := by
  obtain ⟨a,b,k,W,Z,K,G⟩ := interiorGuard (quotient q r n) (RationalShiftFactor0000.origin_nonzero q r n N)
  obtain ⟨L,P,E⟩ := BoundedPoleError0000.checkedRationalError p q r n N K G ⟨SignedOrderCore.weak W,SignedOrderCore.weak Z⟩
  refine ⟨a,b,L,W,Z,P,fun h H V => E h H ?_⟩
  have B : (eval h (quotient q r n)).v≠0 := by
    intro A
    have D := G h H
    unfold Away at D
    rw [A,Int.neg_zero,Int.mul_zero] at D
    exact Int.not_le_of_gt (eval h (quotient q r n)).pos (D.elim id id)
  intro A
  have D := (MasonSupportZero.zeroRecode (RationalShiftFactor0000.exact_read q r h n N)).mp A
  exact (Int.mul_ne_zero (powerNonzero h V n) B) D

theorem twoSamples {a b : Value} (A : CutAudit.lt a (atom 0))
    (B : CutAudit.lt (atom 0) b) :
    (∃ x, InWindow x a b ∧ x.v<0) ∧ (∃ y, InWindow y a b ∧ 0<y.v) := by
  have L := HybridFrontierDepth2310.midpointStrict A
  have R := HybridFrontierDepth2310.midpointStrict B
  refine ⟨⟨_,⟨SignedOrderCore.weak L.1,Spike.Stack.transV (SignedOrderCore.weak L.2) (SignedOrderCore.weak B)⟩,?_⟩,
    ⟨_,⟨Spike.Stack.transV (SignedOrderCore.weak A) (SignedOrderCore.weak R.1),SignedOrderCore.weak R.2⟩,?_⟩⟩
  · simpa [CutAudit.lt,atom] using L.2
  · simpa [CutAudit.lt,atom] using R.1

#print axioms twoSamples
#print axioms interiorGuard
#print axioms twoSidedError
end CoefficientPole.TwoSidedRationalPole0005
