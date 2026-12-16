import GeometricNames0100
import CompletedJetWitness0055
import CompletedTaylorCleared0055
set_option autoImplicit false
namespace CoefficientPole.CofinalError0105
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedBivariatePolynomial0030 (evaluate)
open NamedContinuity (Center)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open HigherQuotientRemainder0050 (slots)
open SymbolicLeadingReceipt0000 (stockSlot)
open CompletedHornerArithmetic0055 (horner)
open SignedOrderCore (positive)
open GeometricNames0100 (Error closePair eventualScale)
open SymbolicResidual0015 (disp)

/-- Cofinal synchronous samples suffice even for independent output names. -/
theorem converge (F : Nat → Family) (G : Family) (CF : ∀ m, Cauchy (F m)) (CG : Cauchy G)
    {L : Int} (L0 : 0<L) (H : ∀ m i, ∃ u v, Late (F m) i u ∧ Late G i v ∧ Error m L u v) :
    ∀ j : Int, 0<j → ∃ n : Nat, ∀ m, n≤m → Close j (F m) G := by
  intro j J
  have J2 := Int.mul_pos (positive 1) J
  have J4 := Int.mul_pos (positive 1) J2
  obtain ⟨n,N⟩ := eventualScale J4 L0
  refine ⟨n,fun m M => ?_⟩
  obtain ⟨r,R⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree (F m) (F m) from ⟨CF m,CF m⟩) J2
  obtain ⟨s,S⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree G G from ⟨CG,CG⟩) J4
  obtain ⟨u,v,U,V,E⟩ := H m (max r s)
  refine ⟨max r s,fun x y X Y => ?_⟩
  exact TubeAtlas.near_join (R x u (lower_cutoff (Nat.le_max_left r s) X)
    (lower_cutoff (Nat.le_max_left r s) U)) (TubeAtlas.near_join (closePair J4 (N m M) E)
    (S v y (lower_cutoff (Nat.le_max_right r s) V) (lower_cutoff (Nat.le_max_right r s) Y)))

def prefixName (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) (m : Nat) : Family :=
  horner (evaluate a b disp X Y) (CompletedJetWitness0055.coefficients p q l k m a b X)

theorem transfer (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {n L : Int}
    (N : 0<n) (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (F : Value → Value → Value) (CF : Cauchy (evaluate a b F X Y)) (L0 : 0<L)
    (E : ∀ m x y, InWindow x a b → InWindow y a b →
      Error m L (FiniteHornerModulus.eval (disp x y)
        (RationalJetPrefix0055.jet (slots q k x) (slots p l x) m)) (F x y)) :
    ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m →
      Close j (prefixName p q l k a b X Y m) (evaluate a b F X Y) := by
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O HX HY
  apply converge _ _ (fun m => (CompletedHornerArithmetic0055.completed DS DC _
    (CompletedJetWitness0055.available p q l k m N O HX G)).2) CF L0
  intro m i
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O HX (positive i)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (positive i)
  have readout (f : Value → Value → Value) : Late (evaluate a b f X Y) i (f x y) :=
    ⟨i,Nat.le_refl i,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩
  exact ⟨_,_,CompletedHornerArithmetic0055.witness (readout disp) _ _
    (CompletedJetWitness0055.witness p q l k m (Nat.le_refl i) ⟨WX,VX⟩ CX),
    readout F,E m x y ⟨WX,VX⟩ ⟨WY,VY⟩⟩

#print axioms converge
#print axioms transfer
end CoefficientPole.CofinalError0105
