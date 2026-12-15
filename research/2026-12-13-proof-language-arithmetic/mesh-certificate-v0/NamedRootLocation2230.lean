import NamedRootIsolation2225
import BernsteinConstantZero2200
set_option autoImplicit false
namespace CoefficientPole.NamedRootLocation2230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RelationalTail (Family Late Lower Upper Sep)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open BernsteinLocalMargin2140 (namedImage zeroSep)
open MovingWindow (Near atom)
open MetricChart (Close)
open RationalProgram (Away)
open WindowSlope (le)
open PoleFixture (In)

def Excluded (p : Row) (a b q : Value) (m k : Int) : Prop :=
  ∀ x, In a b x → Near m q x → Away k (read p x)

private theorem zeroTail {F : Family} (Z : Agree F (constant (atom 0))) {k : Int} (K : 0<k) :
    ∃ n, ∀ x, Late F n x → ¬Away k x := by
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree Z K
  refine ⟨n,fun x X H => ?_⟩
  have T := N x (atom 0) X ⟨n,Nat.le_refl _,rfl⟩
  exact ((zeroSep k _).mpr H).elim T.2 T.1

theorem locateWith (p : Row) {a b q : Value} (AB : le a b)
    {m k : Int} (M : 0<m) (K : 0<k) (E : Excluded p a b q m k)
    {X : Family} (C : Center a b X)
    (Z : Agree (namedImage p a b X) (constant (atom 0))) :
    (∃ n, ∀ v, Late X n v → Sep (2*m) v q) ∨
      (∃ n, ∀ v, Late X n v → Sep (2*m) q v) := by
  obtain ⟨i,I⟩ := zeroTail Z K
  have MM : 0<2*m := Int.mul_pos (by decide) M
  obtain ⟨x,L,R,A,B⟩ := NamedContinuity.both AB C MM (SignedOrderCore.positive i)
  have N := I (read p x) ⟨i,Nat.le_refl _,x,⟨L,R⟩,B,rfl⟩
  obtain ⟨j,J⟩ := A
  have J' (v : Value) (V : Late X j v) := J v x V ⟨j,Nat.le_refl _,rfl⟩
  by_cases F : q.d*x.d ≤ m*(x.v*q.d-q.v*x.d)
  · exact .inr ⟨j,fun v V => (RelationalTail.split F v).resolve_right (J' v V).1⟩
  · have G : Sep m x q := by
      by_cases G : x.d*q.d ≤ m*(q.v*x.d-x.v*q.d)
      · exact G
      · exact False.elim (N (E x ⟨L,R⟩ ⟨F,G⟩))
    exact .inl ⟨j,fun v V => (RelationalTail.split G v).resolve_left (J' v V).2⟩

theorem fromAway (p : Row) {a b q : Value} (Q : In a b q)
    {k : Int} (K : 0<k) (Z : Away k (read p q)) :
    ∃ m : Int, 0<m ∧ Excluded p a b q m (2*k) := by
  let cs := MasonGuardPacket.coefficients p
  let f := QuotientPacket.expression cs
  have safe : RationalProgram.Safe a b f := QuotientPacket.safe cs
  have KK : 0<2*k := Int.mul_pos (by decide) K
  obtain ⟨M,T⟩ := RationalProgram.modulus safe KK
  refine ⟨_,M,?_⟩
  intro x X N
  have alias (t : Value) : AdjacentSplice.Same (RationalProgram.eval f t) (read p t) := by
    unfold f
    rw [QuotientPacket.expression_eval]
    exact MasonGuardPacket.readPacket p t
  have V := T q x Q X N
  apply (zeroSep (2*k) _).mp
  rcases (zeroSep k _).mpr Z with P|P
  · exact .inl ((RelationalTail.split P (read p x)).resolve_right
      (fun S => V.2 (GaugeReplay.carrySep (alias x).symm (alias q).symm S)))
  · exact .inr ((RelationalTail.split P (read p x)).resolve_left
      (fun S => V.1 (GaugeReplay.carrySep (alias q).symm (alias x).symm S)))

theorem fromNonzero (p : Row) {a b q : Value} (AB : le a b) (Q : In a b q)
    (H : (read p q).v ≠0) {X : Family} (C : Center a b X)
    (Z : Agree (namedImage p a b X) (constant (atom 0))) :
    Upper X q ∨ Lower X q := by
  let k := (read p q).d
  have K : 0<k := (read p q).pos
  have A : Away k (read p q) := by
    have P (v : Int) (V : 1≤v) : k ≤ k*v := by
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left V (Int.le_of_lt K)
    by_cases s : (read p q).v<0
    · exact .inr (P _ (by omega))
    · exact .inl (P _ (by omega))
  obtain ⟨m,M,E⟩ := fromAway p Q K A
  have KK : 0<2*k := Int.mul_pos (by decide) K
  have MM : 0<2*m := Int.mul_pos (by decide) M
  exact (locateWith p AB M KK E C Z).elim
    (fun ⟨n,N⟩ => .inl ⟨2*m,MM,n,N⟩) (fun ⟨n,N⟩ => .inr ⟨2*m,MM,n,N⟩)


theorem outsideStrip (p : Row) {a b s t : Value} (AB : le a b)
    (S : In a b s) (T : In a b t) (ST : le s t)
    {k : Int} (K : 0<k) (E : ∀ x, In s t x → Away k (read p x))
    {X : Family} (C : Center a b X)
    (Z : Agree (namedImage p a b X) (constant (atom 0))) :
    Upper X s ∨ Lower X t := by
  have nonzero (v : Value) (W : Away k v) : v.v≠0 := by
    intro N
    rcases W with A|B
    · exact (Int.not_le.mpr v.pos) (by simpa only [N,Int.mul_zero] using A)
    · exact (Int.not_le.mpr v.pos) (by simpa only [N,Int.neg_zero,Int.mul_zero] using B)
  rcases fromNonzero p AB S (nonzero _ (E s ⟨Int.le_refl _,ST⟩)) C Z with L|L
  · exact .inl L
  rcases fromNonzero p AB T (nonzero _ (E t ⟨ST,Int.le_refl _⟩)) C Z with R|R
  · exfalso
    obtain ⟨i,I,j,J⟩ := L
    obtain ⟨h,H,l,V⟩ := R
    obtain ⟨n,N⟩ := zeroTail Z K
    let d := i+h+((n:Int)+1)
    have D : 0<d := by dsimp only [d]; omega
    obtain ⟨x,aX,bX,CX⟩ := NamedContinuity.approximate AB C D
    obtain ⟨o,O⟩ := CX
    obtain ⟨w,W⟩ := C.1 (o+j+l)
    have NL := J w (RelationalTail.lower_cutoff (show j≤o+j+l by omega) W)
    have NR := V w (RelationalTail.lower_cutoff (show l≤o+j+l by omega) W)
    have near := O w x (RelationalTail.lower_cutoff (show o≤o+j+l by omega) W) ⟨o,Nat.le_refl _,rfl⟩
    have scaled {u v : Value} {m : Int} (M : 0<m) (md : m≤d) (F : Sep m u v) :
        Sep d u v :=
      Int.le_trans F (Int.mul_le_mul_of_nonneg_right md
        (Int.le_of_lt ((SignedOrderCore.gap _ _).mp (RelationalTail.pos M F))))
    have sX : le s x := by
      unfold le
      apply Int.le_of_not_gt
      intro V
      exact near.2 (scaled I (show i≤d by dsimp only [d]; omega)
        (CutMesh.left I (SignedOrderCore.weak V) NL))
    have xT : le x t := by
      unfold le
      apply Int.le_of_not_gt
      intro V
      exact near.1 (scaled H (show h≤d by dsimp only [d]; omega)
        (CutMesh.right H (SignedOrderCore.weak V) NR))
    have P := NamedContinuity.clip (show (0:Int)<(n:Int)+1 by omega)
      (show (n:Int)+1≤d by dsimp only [d]; omega) ⟨o,O⟩
    exact N _ ⟨n,Nat.le_refl _,x,⟨aX,bX⟩,P,rfl⟩ (E x ⟨sX,xT⟩)
  · exact .inr R

#print axioms outsideStrip
#print axioms locateWith
#print axioms fromAway
#print axioms fromNonzero
end CoefficientPole.NamedRootLocation2230
