import NamedPolePrecision0015
set_option autoImplicit false
namespace CoefficientPole.NamedPoleRelative0020
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedRootUniquenessInterface2225 (RootAt)
open RelationalTail (Family)
open WindowOscillation (InWindow)
open NamedContinuity (Center approximate clip)
open MetricChart (Close)
open NamedGraph (constant)
open SquarefreeGuardTransfer (mag)
open AdjacentSplice (Same same_trans)

def Smaller (m : Int) (x y : Value) : Prop :=
  m*mag x.v*y.d < mag y.v*x.d

private theorem readAlias (q : Row) {x y : Value} (S : Same x y) : Same (read q x) (read q y) :=
  same_trans (MasonGuardPacket.readPacket q x).symm
    (same_trans (HornerPacket.eval_same (MasonGuardPacket.coefficients q) S) (MasonGuardPacket.readPacket q y))

/-- For any fixed admissible punctured input, every sufficiently fine center
    reading has relatively small denominator value and is distinct from it. -/
theorem threshold (q : Row) {a b y : Value} {X : Family}
    (D : RootAt q a b X) (Y : (read q y).v≠0) {m : Int} (M : 0<m) :
    ∃ i : Nat, ∀ x, InWindow x a b → Close (Int.ofNat i+1) X (constant x) →
      Smaller m (read q x) (read q y) ∧ ¬Same x y := by
  have J := Int.mul_pos M (read q y).pos
  obtain ⟨i,I⟩ := NamedMultiplicity2315.zeroTail D.2 J
  refine ⟨i,fun x W H => ?_⟩
  have X0 := I (read q x) ⟨i,Nat.le_refl _,x,W,H,rfl⟩
  have B : (m*(read q y).d)*mag (read q x).v < (read q x).d :=
    Int.lt_of_not_ge (fun E => X0 ((SquarefreeGuardTransfer.away_mag J).mpr E))
  have P : 1≤mag (read q y).v := Int.ofNat_le.mpr (Int.natAbs_pos.mpr Y)
  have T : Smaller m (read q x) (read q y) := by
    unfold Smaller
    rw [show m*mag (read q x).v*(read q y).d=(m*(read q y).d)*mag (read q x).v by ac_rfl]
    apply Int.lt_of_lt_of_le B
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right P (Int.le_of_lt (read q x).pos)
  refine ⟨T,fun E => ?_⟩
  have F := SquarefreeGuardTransfer.same_mag (readAlias q E)
  unfold Smaller at T
  rw [Int.mul_assoc,F] at T
  have U : 1≤m := Int.add_one_le_iff.mpr M
  have N : 0≤mag (read q y).v*(read q x).d :=
    Int.mul_nonneg (Int.ofNat_zero_le _) (Int.le_of_lt (read q x).pos)
  exact Int.not_le_of_gt T (by simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right U N)

theorem pairSupply (q : Row) (Q : IntegerPseudoEuclid.Live q.num) {a b : Value}
    (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X) (j : Nat) :
    ∃ y, InWindow y a b ∧ Close (Int.ofNat j+1) X (constant y) ∧ (read q y).v≠0 ∧
      ∀ m t : Int, 0<m → 0<t →
        ∃ x, InWindow x a b ∧ Close (Int.ofNat j+1) X (constant x) ∧ Close t X (constant x) ∧
          Smaller m (read q x) (read q y) ∧ ¬Same x y := by
  obtain ⟨y,W,Y,V⟩ := ActualQuotientSingularity2330.inputSupply q Q AB D.1 j
  refine ⟨y,W,Y,V,fun m t M T => ?_⟩
  obtain ⟨i,I⟩ := threshold q D V M
  let n := max i j
  have P : 0 < Int.ofNat n+1 := SignedOrderCore.positive n
  obtain ⟨x,A,B,H,C⟩ := NamedContinuity.both (SignedOrderCore.weak AB) D.1 P T
  have F (l : Nat) (L : l≤n) : Close (Int.ofNat l+1) X (constant x) :=
    clip (SignedOrderCore.positive l) (Int.add_le_add_right (Int.ofNat_le.mpr L) _) H
  exact ⟨x,⟨A,B⟩,F j (Nat.le_max_right ..),C,I x ⟨A,B⟩ (F i (Nat.le_max_left ..))⟩

#print axioms threshold
#print axioms pairSupply
end CoefficientPole.NamedPoleRelative0020
