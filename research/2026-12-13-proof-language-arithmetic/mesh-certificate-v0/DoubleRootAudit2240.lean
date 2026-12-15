import ZeroSeamAudit2235
import RawQuadraticVertex2210
import NamedRootLocation2230
set_option autoImplicit false
namespace CoefficientPole.DoubleRootAudit2240
open ModulusZone (Value)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open NamedRootUniquenessInterface2225 (RootAt)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open PoleFixture (In)
open RelationalTail (Family)
open RawQuadraticVertex2210 (vertex stockQuad)

theorem transfer_center {a b : Value} {X Y : Family}
    (CX : Center a b X) (SY : RelationalTail.Supply Y) (CY : RelationalTail.Cauchy Y)
    (E : Agree X Y) : Center a b Y := by
  refine ⟨SY,CY,fun q Q => RelationalTail.lower_transfer CX.1 E.1 (CX.2.2.1 q Q),
    ?_⟩
  intro q Q
  obtain ⟨k,K,n,T⟩ := CX.2.2.2 q Q
  have KK : 0<2*k := Int.mul_pos (by decide) K
  obtain ⟨m,M⟩ := E.2 _ KK
  obtain ⟨x,H⟩ := CX.1 (n+m)
  exact ⟨2*k,KK,m,fun y Y =>
    (RelationalTail.split (T x (RelationalTail.lower_cutoff (Nat.le_add_right _ _) H)) y).resolve_left
      (M y x Y (RelationalTail.lower_cutoff (Nat.le_add_left _ _) H))⟩

theorem separated_nonzero_seam (p : Row) (a q b : Value) (X Y : Family)
    (O : le a q) (S : (read p q).v ≠0) (L : RootAt p a q X) (R : RootAt p q b Y) :
    ¬ Agree X Y := by
  intro E
  have C := transfer_center R.1 L.1.1 L.1.2.1 ⟨E.2,E.1⟩
  exact S (QuadraticIrrationalAudit2230.rational_read_of_root p a q q X
    ⟨O,Int.le_refl _⟩ (ZeroSeamAudit2235.adjacentAgree L.1 C) L.2)

theorem double_root_present (p : Row) (a b : Value) (c l q : Int)
    (P : p.num = [c,l,q]) (G : q≠0) (D : l*l=4*q*c)
    (I : In a b (vertex l q G)) :
    RootAt p a b (constant (vertex l q G)) := by
  have Z : (read p (vertex l q G)).v=0 := by
    apply (RawNumeratorZero.fractionFree (p:=p) (vertex l q G)).mp
    rw [P]
    exact RawQuadraticVertex2210.repeated c l q G D
  exact ⟨BernsteinLocalMargin2140.rationalCenter I,
    BernsteinConstantZero2200.rational_named_zero p a b _ I Z⟩


open AdjacentSplice (Same)
theorem square_factor (c l q v d : Int) (D : l*l=4*q*c) :
    (2*q*v+l*d)*(2*q*v+l*d) = (4*q)*(c*d*d+l*v*d+q*v*v) := by
  simp only [Int.add_mul,Int.mul_add]
  have A : (2*q*v)*(2*q*v) = (4*q)*(q*v*v) := by
    rw [show (4:Int)=2*2 by decide]; ac_rfl
  have B : (l*d)*(l*d) = (4*q)*(c*d*d) := by
    rw [show (l*d)*(l*d)=(l*l)*(d*d) by ac_rfl,D]
    ac_rfl
  have C : (2*q*v)*(l*d) = (2*q)*(l*v*d) := by ac_rfl
  have E : (l*d)*(2*q*v) = (2*q)*(l*v*d) := by ac_rfl
  have F : (4*q)*(l*v*d) = (2*q)*(l*v*d)+(2*q)*(l*v*d) := by
    rw [show (4:Int)=2+2 by decide,Int.add_mul,Int.add_mul]
  rw [A,B,C,E,F]
  omega

private theorem vertex_eq (l q : Int) (G : q≠0) (x : Value) :
    Same x (vertex l q G) ↔ 2*q*x.v+l*x.d=0 := by
  by_cases Q : 0<q
  · rw [vertex,dif_pos Q]
    change x.v*(2*q) = -l*x.d ↔ _
    rw [Int.neg_mul,Int.mul_comm x.v (2*q)]
    exact ⟨fun H => by rw [H,Int.add_comm,PairArithmetic.inverse],
      fun H => Int.eq_of_sub_eq_zero (by rw [Int.sub_eq_add_neg,Int.neg_neg]; exact H)⟩
  · rw [vertex,dif_neg Q]
    change x.v*(2*(-q)) = l*x.d ↔ _
    rw [Int.mul_neg,Int.mul_neg,Int.mul_comm x.v (2*q)]
    exact ⟨fun H => by rw [←H,PairArithmetic.inverse],
      fun H => (Int.eq_of_sub_eq_zero (by rw [Int.sub_eq_add_neg,Int.add_comm,Int.neg_neg]; exact H)).symm⟩

theorem every_rational_root_vertex (p : Row) (c l q : Int) (P : p.num=[c,l,q])
    (G : q≠0) (D : l*l=4*q*c) (x : Value) :
    (read p x).v=0 ↔ Same x (vertex l q G) := by
  rw [vertex_eq]
  constructor
  · intro Z
    have T := (RawNumeratorZero.fractionFree (p:=p) x).mpr Z
    rw [P,stockQuad] at T
    have E := (Int.mul_eq_zero.mp T).resolve_left (Int.ne_of_gt x.pos)
    have B := square_factor c l q x.v x.d D
    rw [E,Int.mul_zero] at B
    exact (Int.mul_eq_zero.mp B).elim id id
  · intro Z
    apply (RawNumeratorZero.fractionFree (p:=p) x).mp
    rw [P,stockQuad]
    have B := square_factor c l q x.v x.d D
    rw [Z,Int.zero_mul] at B
    have N : 4*q ≠0 := by
      intro H
      exact (Int.mul_eq_zero.mp H).elim (by decide) G
    rw [(Int.mul_eq_zero.mp B.symm).resolve_left N,Int.mul_zero]

#print axioms transfer_center
#print axioms separated_nonzero_seam
#print axioms double_root_present
#print axioms square_factor
#print axioms vertex_eq
#print axioms RawNumeratorZero.fractionFree
#print axioms every_rational_root_vertex
end CoefficientPole.DoubleRootAudit2240
