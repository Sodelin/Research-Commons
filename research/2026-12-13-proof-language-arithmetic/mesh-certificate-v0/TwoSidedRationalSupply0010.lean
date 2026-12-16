import TwoSidedRationalPole0005
set_option autoImplicit false
namespace CoefficientPole.TwoSidedRationalSupply0010
open ModulusZone (Value)
open MovingWindow (atom Near)
open NamedGraph (constant)
open WindowOscillation (InWindow)
open CutAudit (lt)
open SquarefreeGuardTransfer (mag)

private theorem strictLeft {a : Value} (L : RelationalTail.Lower (constant (atom 0)) a) :
    lt a (atom 0) := by
  obtain ⟨k,K,n,H⟩ := L
  exact RelationalTail.pos K (H _ ⟨n,Nat.le_refl _,rfl⟩)

private theorem strictRight {b : Value} (U : RelationalTail.Upper (constant (atom 0)) b) :
    lt (atom 0) b := by
  obtain ⟨k,K,n,H⟩ := U
  exact RelationalTail.pos K (H _ ⟨n,Nat.le_refl _,rfl⟩)

private theorem nearMag {k : Int} {x : Value}
    (C : MetricChart.Close k (constant (atom 0)) (constant x)) :
    k*mag x.v<x.d := by
  obtain ⟨j,J⟩ := C
  have N := J (atom 0) x ⟨j,Nat.le_refl _,rfl⟩ ⟨j,Nat.le_refl _,rfl⟩
  rcases Int.natAbs_eq x.v with A|A
  · change x.v=mag x.v at A
    apply Int.lt_of_not_ge
    intro H
    apply N.1
    simp only [RelationalTail.Sep,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero]
    rwa [A]
  · change x.v= -mag x.v at A
    apply Int.lt_of_not_ge
    intro H
    apply N.2
    have E : -x.v=mag x.v := by
      have B := congrArg Int.neg A
      change -x.v = -(-mag x.v) at B
      simpa only [Int.neg_neg] using B
    simp only [RelationalTail.Sep,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.zero_sub]
    rwa [E]

theorem twoSidedArbitrary {a b : Value} (L : lt a (atom 0)) (U : lt (atom 0) b)
    {k : Int} (K : 0<k) :
    (∃ x, InWindow x a b ∧ x.v<0 ∧ k*mag x.v<x.d) ∧
    (∃ y, InWindow y a b ∧ 0<y.v ∧ k*mag y.v<y.d) := by
  have A := SignedOrderCore.weak L
  have B := SignedOrderCore.weak U
  have C := BernsteinLocalMargin2140.rationalCenter ⟨A,B⟩
  obtain ⟨c,d,AC,_,DB,_,_,H,J,T⟩ :=
    RemovableLocalGuard2335.relativeChart (Spike.Stack.transV A B) C K
  have l : lt c (atom 0) := H.elim (fun E => E.symm ▸ L) strictLeft
  have u : lt (atom 0) d := J.elim (fun E => E.symm ▸ U) strictRight
  obtain ⟨⟨x,Hx,Sx⟩,⟨y,Hy,Sy⟩⟩ := TwoSidedRationalPole0005.twoSamples l u
  have W {z : Value} (R : InWindow z c d) : InWindow z a b :=
    ⟨Spike.Stack.transV AC R.1,Spike.Stack.transV R.2 DB⟩
  exact ⟨⟨x,W Hx,Sx,nearMag (T x Hx)⟩,⟨y,W Hy,Sy,nearMag (T y Hy)⟩⟩

#print axioms twoSidedArbitrary
end CoefficientPole.TwoSidedRationalSupply0010
