import ActualQuotientSingularity2330
import NamedLeadingBivariate0010
set_option autoImplicit false
namespace CoefficientPole.NamedPolePrecision0015
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedRootUniquenessInterface2225 (RootAt)
open RelationalTail (Family)
open WindowOscillation (InWindow)
open NamedContinuity (Center approximate clip reverse join)
open MetricChart (Close)
open MovingWindow (Near)
open NamedGraph (constant)
open RationalReduction2325 (residualDen)
open ReducedPoleGrowth2330 (Beyond)

private theorem pairNear {X : Family} {k : Int} {x y : Value}
    (S : RelationalTail.Supply X)
    (A : Close (2*k) X (constant x)) (B : Close (2*k) X (constant y)) : Near k x y := by
  obtain ⟨j,V⟩ := join S (reverse A) B
  exact V x y ⟨j,Nat.le_refl _,rfl⟩ ⟨j,Nat.le_refl _,rfl⟩

theorem independentlyFine (q : Row) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (C : Center a b X)
    {k : Int} (K : 0<k) :
    ∃ x, InWindow x a b ∧ Close (2*k) X (constant x) ∧ (read q x).v≠0 ∧
      ∀ t : Int, 0<t → ∃ y, InWindow y a b ∧ Close t X (constant y) ∧ Near k x y := by
  have D : 0<2*k := Int.mul_pos (by decide) K
  obtain ⟨i,I⟩ := SignedOrderCore.oneRep D
  obtain ⟨x,W,A,V⟩ := ActualQuotientSingularity2330.inputSupply q Q AB C i
  change 2*k=Int.ofNat i+1 at I
  change Close (Int.ofNat i+1) X (constant x) at A
  rw [← I] at A
  refine ⟨x,W,A,V,fun t T => ?_⟩
  obtain ⟨y,L,U,B,H⟩ := NamedContinuity.both (SignedOrderCore.weak AB) C T D
  exact ⟨y,⟨L,U⟩,B,pairNear C.1 A H⟩

/-- At a genuine residual pole, choose a defined original quotient reading
    beyond a desired magnitude. With that input held fixed, the separately
    chosen center sample can be arbitrarily precise. -/
theorem escapingIndependent (p q : Row) (Q : IntegerPseudoEuclid.Live q.num)
    (R : RationalReduction2325.Result p q) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : RootAt (residualDen R) a b X)
    (M : Int) {k : Int} (K : 0<k) :
    ∃ x, InWindow x a b ∧ Close (2*k) X (constant x) ∧ (read q x).v≠0 ∧
      Beyond M (QuotientPacket.val (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients q) x) ∧
      ∀ t : Int, 0<t → ∃ y, InWindow y a b ∧ Close t X (constant y) ∧ Near k x y := by
  obtain ⟨_,T⟩ := ActualQuotientSingularity2330.actualPole R Q AB D
  obtain ⟨n,N⟩ := T M
  have Dk : 0<2*k := Int.mul_pos (by decide) K
  obtain ⟨i,I⟩ := SignedOrderCore.oneRep Dk
  change 2*k=Int.ofNat i+1 at I
  let m := max i n
  obtain ⟨x,W,A,V⟩ := ActualQuotientSingularity2330.inputSupply q Q AB D.1 m
  have H : 2*k≤Int.ofNat m+1 := by
    rw [I]; exact Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_left ..)) _
  have Ax := clip Dk H A
  refine ⟨x,W,Ax,V,N _ ⟨m,Nat.le_max_right ..,x,W,A,V,rfl⟩,fun t T => ?_⟩
  obtain ⟨y,L,U,B,G⟩ := NamedContinuity.both (SignedOrderCore.weak AB) D.1 T Dk
  exact ⟨y,⟨L,U⟩,B,pairNear D.1.1 Ax G⟩

#print axioms independentlyFine
#print axioms escapingIndependent
end CoefficientPole.NamedPolePrecision0015
