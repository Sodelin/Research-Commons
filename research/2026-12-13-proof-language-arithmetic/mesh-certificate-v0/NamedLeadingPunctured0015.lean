import NamedLeadingTail0015
set_option autoImplicit false
namespace CoefficientPole.NamedLeadingPunctured0015
open ModulusZone (Value)
open AdjacentSplice (Same)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read E)
open NamedLeadingBivariate0010 (leading)
open SymbolicLeadingReceipt0000 (stockSlot)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic

def punctured (p q : Row) (k : Nat) (a b : Value) (X : Family) : Family :=
  fun i v => ∃ x y, InWindow x a b ∧ InWindow y a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) X (constant y) ∧
    ¬Same x y ∧ v=NamedLeadingBivariate0010.leading p q k x y

private def linear (x : Value) : Row := MasonGuardBezout.intRow [-x.v,x.d]

private theorem live (x : Value) : IntegerPseudoEuclid.Live (linear x).num := by
  exact ⟨1,show x.d ≠ 0 from Int.ne_of_gt x.pos⟩

private theorem cut {x y : Value} (H : Same x y) : (read (linear x) y).v=0 := by
  have A : x.v*y.d=y.v*x.d := H
  simp [MasonGuardRational.read,linear,MasonGuardBezout.intRow,E,FiniteHornerModulus.eval,
    EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,MovingWindow.atom,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [←Int.mul_assoc, ←A]; simp only [Int.mul_neg];
  rw [Int.mul_comm y.d (y.d * x.v),Int.mul_comm y.d x.v,Int.add_right_neg]

theorem supply (p q : Row) (k : Nat) {a b : Value} (O : CutAudit.lt a b)
    {X : Family} (H : Center a b X) : Supply (punctured p q k a b X) := by
  intro i
  obtain ⟨x,A,B,C⟩ := NamedContinuity.approximate (weak O) H (positive i)
  obtain ⟨y,D,F,V⟩ := ActualQuotientSingularity2330.inputSupply (linear x) (live x) O H i
  exact ⟨_,i,Nat.le_refl _,x,y,⟨A,B⟩,D,C,F,fun E => V (cut E),rfl⟩

theorem completion (p q : Row) (k : Nat) {n : Int} (P : 0<n)
    {a b : Value} (O : CutAudit.lt a b)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    {X : Family} (H : Center a b X) :
    Supply (punctured p q k a b X) ∧ Cauchy (punctured p q k a b X) ∧
      Agree (punctured p q k a b X) (ReducedCompletionAgreement2330.raw p (stockSlot q k) a b X) := by
  obtain ⟨_,C,A⟩ := NamedLeadingTail0015.completion p q k P G (weak O) H
    (Y:=punctured p q k a b X) (by rintro i v ⟨x,y,U,V,P,Q,_,E⟩; exact ⟨x,y,U,V,P,Q,E⟩)
  exact ⟨supply p q k O H,C,A⟩

#print axioms supply
#print axioms completion
end CoefficientPole.NamedLeadingPunctured0015
