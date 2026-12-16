import CompletedPuncturedOuter0030
set_option autoImplicit false
namespace CoefficientPole.CompletedPuncturedCauchy0030
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open RelationalTail (Family Supply Cauchy)
open NamedBivariatePolynomial0030 (evaluate)
open FiniteQuotientModulus (Control horner)
open FiniteHornerModulus (eval)
open MasonGuardRational (read E)
open MasonGuardPacket (coefficients inverseStock)
open SymbolicResidual0015 (disp)
open RationalShiftFactor0000 (power)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
local notation "M" => RealLinear.mul

variable {a b : Value}
private theorem fixed (c : Value) : Control (fun _ _ => c) a b := by
  have B := FiniteScalarModulus.major_bounds c
  refine ⟨⟨_,B.1,fun _ _ _ _ => B.2⟩,?_⟩
  intro j J
  have H : ¬RelationalTail.Sep j c c :=
    fun e => SignedOrderCore.noLt (SignedOrderCore.refl _) (RelationalTail.pos J e)
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨H,H⟩⟩

private theorem fst : Control (fun x _ => x) a b := by
  obtain ⟨N,P,B⟩ := CubicTiltFTC.major a b
  exact ⟨⟨N,P,fun x _ W _ => B x W⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ H _ => H⟩⟩

private theorem mulAssoc (a b c : Value) : M (M a b) c = M a (M b c) := by
  cases a; cases b; cases c
  simp only [RealLinear.mul,Int.mul_assoc]

theorem complete (p q : Row) (k : Nat) {X Y : Family} (O : WindowSlope.le a b)
    (H : Center a b X) (T : Center a b Y) (G : CompletedPuncturedOuter0030.SampleAway q a b Y) :
    Supply (evaluate a b (NamedSynchronized0020.normalized p q k) X Y) ∧
    Cauchy (evaluate a b (NamedSynchronized0020.normalized p q k) X Y) := by
  have D : Control disp a b := fst.flip.sum fst.reflect
  have P (i : Nat) : Control (fun x y => power (disp x y) i) a b := by
    induction i with
    | zero => exact fixed (atom 1)
    | succ i ih => exact D.product ih
  have F := (P k).product (horner (coefficients p)).flip
  have Q : Control (fun _ y => read q y) a b := (fixed (inverseStock q)).product (horner (q.num.map atom)).flip
  obtain ⟨n,N,r,R⟩ := G
  have B := NamedBivariateGuard0030.completion O H T F Q N
    ⟨r,by
      rintro _ ⟨s,I,x,y,WX,WY,CX,CY,rfl⟩
      exact R y WY (NamedContinuity.clip (positive r) (Int.add_le_add_right (Int.ofNat_le.mpr I) _) CY)⟩
  have E : NamedBivariateGuard0030.quotient
      (fun x y => M (power (disp x y) k) (eval y (coefficients p))) (fun _ y => read q y) =
      NamedSynchronized0020.normalized p q k := by
    funext x y
    unfold NamedBivariateGuard0030.quotient NamedSynchronized0020.normalized
    exact mulAssoc _ _ _
  rwa [E] at B
#print axioms complete
end CoefficientPole.CompletedPuncturedCauchy0030
