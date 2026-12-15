import ExecutableRawDecision1945
import BernsteinLocalMarginNamed2145
import CutHost
set_option autoImplicit false
namespace CoefficientPole.BernsteinBracketNamed2200
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedGraph (Agree image constant)
open RelationalTail (Family Late Supply Sep lower_cutoff)
open MovingWindow (atom)
open WindowSlope (le)

theorem agree_image (p : Row) {F : Family} {a b : Value}
    (C : NamedContinuity.Center a b F) (W : ∀ x, Late F 0 x → PoleFixture.In a b x)
    (Z : MasonRepresentedZero.IsZero (read p) F) :
    Agree (BernsteinLocalMargin2140.namedImage p a b F) (constant (atom 0)) := by
  have sample (i n : Nat) : ∃ x, Late F n x ∧ Late (BernsteinLocalMargin2140.namedImage p a b F) i (read p x) := by
    obtain ⟨j,J⟩ := C.2.1 ((i:Int)+1) (by omega)
    obtain ⟨x,X⟩ := C.1 (j+n)
    have A := lower_cutoff (Nat.le_add_right j n) X
    have B := lower_cutoff (Nat.le_add_left n j) X
    refine ⟨x,B,i,Nat.le_refl _,x,W x (lower_cutoff (Nat.zero_le n) B),⟨j,?_⟩,rfl⟩
    rintro t y T ⟨_,_,E⟩
    change y=x at E
    subst y
    exact ⟨J x t A T,J t x T A⟩
  have YC := BernsteinLocalMargin2140.namedCauchy (p:=p) C
  constructor
  · intro k K
    have K2 := Int.mul_pos (show (0:Int)<2 by decide) K
    obtain ⟨i,I⟩ := YC (2*k) K2
    obtain ⟨n,N⟩ := Z.1 (2*k) K2
    obtain ⟨x,⟨s,S,A⟩,Y⟩ := sample i n
    refine ⟨i,?_⟩
    rintro u v U ⟨_,_,rfl⟩ E
    rcases RelationalTail.split E (read p x) with H|H
    · exact N _ _ ⟨s,S,x,A,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ H
    · exact I u _ U Y H
  · intro k K
    have K2 := Int.mul_pos (show (0:Int)<2 by decide) K
    obtain ⟨i,I⟩ := YC (2*k) K2
    obtain ⟨n,N⟩ := Z.2 (2*k) K2
    obtain ⟨x,⟨s,S,A⟩,Y⟩ := sample i n
    refine ⟨i,?_⟩
    rintro u v ⟨_,_,rfl⟩ V E
    rcases RelationalTail.split E (read p x) with H|H
    · exact I _ v Y V H
    · exact N _ _ ⟨n,Nat.le_refl _,rfl⟩ ⟨s,S,x,A,rfl⟩ H

theorem constructive (p : Row) {a b : Value} (AB : le a b) (H : MasonGridRoot.BoundedRoot a b (read p)) :
    ∃ X : Family, NamedContinuity.Center a b X ∧
      Agree (BernsteinLocalMargin2140.namedImage p a b X) (constant (atom 0)) := by
  obtain ⟨F,C,W,Z⟩ := H
  let P := CutHost.value C
  let X := CutHost.name P
  let U : Family := fun n v => X n v ∨ F n v
  have R := CutHost.name_exact P
  have N (n : Nat) : ¬¬ ∃ x, Late F n x := by
    intro B
    let z := atom 0
    exact (show ¬CutShape.lt z z from Int.lt_irrefl _)
      (C.separated z z ⟨1,by decide,n,fun x L => False.elim (B ⟨x,L⟩)⟩
        ⟨1,by decide,n,fun x L => False.elim (B ⟨x,L⟩)⟩)
  -- The original cut and its canonical name can be interleaved.
  have anyLate {n : Nat} {v : Value} (w : Late U n v) : Late X n v ∨ Late F n v := by
    obtain ⟨j,J,E⟩ := w
    exact E.elim (fun e => .inl ⟨j,J,e⟩) (fun e => .inr ⟨j,J,e⟩)
  have low (q : Value) (Q : P.L q) : RelationalTail.Lower U q := by
    obtain ⟨i,I,n,T⟩ := (R.2.2 q).1.mpr Q
    obtain ⟨j,J,m,S⟩ := (show RelationalTail.Lower F q from Q)
    refine ⟨max i j,Int.lt_of_lt_of_le I (Int.le_max_left ..),n+m,?_⟩
    intro v L
    rcases anyLate L with E|E
    · have t := T _ (lower_cutoff (Nat.le_add_right _ _) E)
      exact Int.le_trans t (Int.mul_le_mul_of_nonneg_right (Int.le_max_left ..)
        (Int.le_of_lt (SignedOrderCore.gap _ _ |>.mp (RelationalTail.pos I t))))
    · have t := S _ (lower_cutoff (Nat.le_add_left _ _) E)
      exact Int.le_trans t (Int.mul_le_mul_of_nonneg_right (Int.le_max_right ..)
        (Int.le_of_lt (SignedOrderCore.gap _ _ |>.mp (RelationalTail.pos J t))))
  have high (q : Value) (Q : P.U q) : RelationalTail.Upper U q := by
    obtain ⟨i,I,n,T⟩ := (R.2.2 q).2.mpr Q
    obtain ⟨j,J,m,S⟩ := (show RelationalTail.Upper F q from Q)
    refine ⟨max i j,Int.lt_of_lt_of_le I (Int.le_max_left ..),n+m,?_⟩
    intro v L
    rcases anyLate L with E|E
    · have t := T _ (lower_cutoff (Nat.le_add_right _ _) E)
      exact Int.le_trans t (Int.mul_le_mul_of_nonneg_right (Int.le_max_left ..)
        (Int.le_of_lt (SignedOrderCore.gap _ _ |>.mp (RelationalTail.pos I t))))
    · have t := S _ (lower_cutoff (Nat.le_add_left _ _) E)
      exact Int.le_trans t (Int.mul_le_mul_of_nonneg_right (Int.le_max_right ..)
        (Int.le_of_lt (SignedOrderCore.gap _ _ |>.mp (RelationalTail.pos J t))))
  obtain ⟨l,L⟩ := P.left
  obtain ⟨r,Q⟩ := P.right
  have UC := CanonicalCut.consistent P.core L Q low high
  have XC : NamedContinuity.Center a b X := by
    refine ⟨R.1,R.2.1,?_,?_⟩
    · intro q ql
      apply (R.2.2 q).1.mpr
      obtain ⟨k,K,n,T⟩ := (BernsteinLocalMargin2140.rationalCenter (x:=a) (a:=a) (b:=b)
        ⟨SignedOrderCore.refl _,AB⟩).2.2.1 q ql
      exact ⟨k,K,0,fun t V => CutMesh.right K (W t V).1 (T a ⟨n,Nat.le_refl _,rfl⟩)⟩
    · intro q qu
      apply (R.2.2 q).2.mpr
      obtain ⟨k,K,n,T⟩ := (BernsteinLocalMargin2140.rationalCenter (x:=b) (a:=a) (b:=b)
        ⟨AB,SignedOrderCore.refl _⟩).2.2.2 q qu
      exact ⟨k,K,0,fun t V => CutMesh.left K (W t V).2 (T b ⟨n,Nat.le_refl _,rfl⟩)⟩
  refine ⟨X,XC,?_⟩
  have sample (i n : Nat) :
      ¬¬∃ x, Late F n x ∧ Late (BernsteinLocalMargin2140.namedImage p a b X) i (read p x) := by
    intro B
    obtain ⟨j,J⟩ := UC ((i:Int)+1) (by omega)
    apply N (j+n)
    rintro ⟨x,⟨s,S,A⟩⟩
    have a : Late U j x := ⟨s,Nat.le_trans (Nat.le_add_right _ _) S,.inr A⟩
    have b : Late F n x := ⟨s,Nat.le_trans (Nat.le_add_left _ _) S,A⟩
    refine B ⟨x,b,i,Nat.le_refl _,x,W x (lower_cutoff (Nat.zero_le n) b),⟨j,?_⟩,rfl⟩
    rintro t y ⟨v,V,T⟩ ⟨_,_,E⟩
    change y=x at E
    subst y
    have t' : Late U j t := ⟨v,V,.inl T⟩
    exact ⟨J x t a t',J t x t' a⟩
  have YC := BernsteinLocalMargin2140.namedCauchy (p:=p) XC
  constructor
  · intro k K
    have K2 := Int.mul_pos (show (0:Int)<2 by decide) K
    obtain ⟨i,I⟩ := YC (2*k) K2
    obtain ⟨n,N'⟩ := Z.1 (2*k) K2
    refine ⟨i,?_⟩
    rintro u v V ⟨_,_,rfl⟩ E
    apply sample i n
    rintro ⟨x,⟨s,S,A⟩,Y⟩
    rcases RelationalTail.split E (read p x) with H|H
    · exact N' _ _ ⟨s,S,x,A,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ H
    · exact I u _ V Y H
  · intro k K
    have K2 := Int.mul_pos (show (0:Int)<2 by decide) K
    obtain ⟨i,I⟩ := YC (2*k) K2
    obtain ⟨n,N'⟩ := Z.2 (2*k) K2
    refine ⟨i,?_⟩
    rintro u v ⟨_,_,rfl⟩ V E
    apply sample i n
    rintro ⟨x,⟨s,S,A⟩,Y⟩
    rcases RelationalTail.split E (read p x) with H|H
    · exact I _ v Y V H
    · exact N' _ _ ⟨n,Nat.le_refl _,rfl⟩ ⟨s,S,x,A,rfl⟩ H

#print axioms constructive
#print axioms agree_image
end CoefficientPole.BernsteinBracketNamed2200
