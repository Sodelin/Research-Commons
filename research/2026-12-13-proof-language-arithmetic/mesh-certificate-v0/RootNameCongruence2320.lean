import NamedRootLabels2315
set_option autoImplicit false
namespace CoefficientPole.RootNameCongruence2320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinLocalMargin2140 (namedImage)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open RelationalTail (Family Late)
open MovingWindow (atom Near)
open MetricChart (Close)
open NamedRootUniquenessInterface2225 (RootAt)
open WindowSlope (le)

private theorem realNear {x y : Value} {k : Int} (C : Close k (constant x) (constant y)) :
    Near k x y := by
  obtain ⟨n,N⟩ := C
  exact N x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩

theorem imageAgree (p : Row) (a b : Value) {X Y : Family}
    (A : Center a b X) (B : Center a b Y) (E : Agree X Y) :
    Agree (namedImage p a b X) (namedImage p a b Y) := by
  have close (k : Int) (K : 0<k) : Close k (namedImage p a b X) (namedImage p a b Y) := by
    let f := QuotientPacket.expression (MasonGuardPacket.coefficients p)
    have safe : RationalProgram.Safe a b f := QuotientPacket.safe _
    obtain ⟨D,L⟩ := RationalProgram.modulus safe K
    let m := RationalProgram.need a b f k
    change 0<m at D
    let q := 2*(2*m)
    have Q : 0<q := Int.mul_pos (by decide) (Int.mul_pos (by decide) D)
    have U := NamedContinuity.close_of_agree E Q
    refine ⟨q.toNat,?_⟩
    rintro v w ⟨i,I,x,H,C,rfl⟩ ⟨j,J,y,G,F,rfl⟩
    have CX := NamedContinuity.clip Q (show q≤(i:Int)+1 by omega) C
    have CY := NamedContinuity.clip Q (show q≤(j:Int)+1 by omega) F
    have P : Close (2*m) (constant x) Y :=
      NamedContinuity.join A.1 (NamedContinuity.reverse CX) U
    have N := realNear (NamedContinuity.join B.1 P
      (NamedContinuity.clip (Int.mul_pos (by decide) D) (show 2*m≤q by dsimp [q]; omega) CY))
    have M := L x y H G N
    have A' (t : Value) : AdjacentSplice.Same (RationalProgram.eval f t) (read p t) := by
      unfold f
      rw [QuotientPacket.expression_eval]
      exact MasonGuardPacket.readPacket p t
    exact ⟨fun X => M.1 (GaugeReplay.carrySep (A' x).symm (A' y).symm X),
      fun Y => M.2 (GaugeReplay.carrySep (A' y).symm (A' x).symm Y)⟩
  constructor <;> intro k K <;> obtain ⟨n,N⟩ := close k K
  · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · exact ⟨n,fun y x Y X => (N x y X Y).1⟩

theorem transport (p : Row) (a b : Value) (O : le a b) {X Y : Family}
    (S : RelationalTail.Supply Y) (C : RelationalTail.Cauchy Y) (E : Agree X Y)
    (H : RootAt p a b X) : RootAt p a b Y := by
  have CY := CoefficientPole.DoubleRootAudit2240.transfer_center H.1 S C E
  have I := imageAgree p a b H.1 CY E
  exact ⟨CY,NamedGraph.trans (BernsteinLocalMargin2140.namedSupply O H.1) ⟨I.2,I.1⟩ H.2⟩

#print axioms imageAgree
#print axioms transport
end CoefficientPole.RootNameCongruence2320
