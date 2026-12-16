import EulerNarrowBracket0345
set_option autoImplicit false
namespace CoefficientPole.EulerBracketReadings0345
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (atom Near)
open CutHost (Point)
open RealGrid (guess)
open RelationalTail (Late lower_cutoff)
open NamedGraph (constant)
open MetricChart (Close)
open DeductiveEuler0340 (e)

theorem eventually {E : Point} {p q : Value} {k : Int} (K : 0<k)
    (P : E.L p) (Q : E.U q) (N : Near k p q) :
    ∃ n : Nat, ∀ x, Late (guess E) n x → le p x ∧ le x q ∧ Near k p x ∧ Near k x q := by
  obtain ⟨i,I⟩ := RealGrid.left P
  obtain ⟨j,J⟩ := RealGrid.right Q
  refine ⟨max i j,fun x X => ?_⟩
  have PX := I x (lower_cutoff (Nat.le_max_left ..) X)
  have XQ := J x (lower_cutoff (Nat.le_max_right ..) X)
  have L := Int.le_of_lt PX
  have R := Int.le_of_lt XQ
  exact ⟨L,R,
    ⟨fun H => N.1 (CutMesh.right K R H),fun H => Int.not_le_of_gt (RelationalTail.pos K H) L⟩,
    ⟨fun H => N.1 (CutMesh.left K L H),fun H => Int.not_le_of_gt (RelationalTail.pos K H) R⟩⟩

theorem close {E : Point} {p q : Value} {k : Int} (K : 0<k)
    (P : E.L p) (Q : E.U q) (N : Near k p q) :
    Close k (constant p) (guess E) ∧ Close k (guess E) (constant q) := by
  obtain ⟨n,N0⟩ := eventually K P Q N
  constructor
  · refine ⟨n,?_⟩
    rintro _ x ⟨_,_,rfl⟩ X
    exact (N0 x X).2.2.1
  · refine ⟨n,?_⟩
    rintro x _ X ⟨_,_,rfl⟩
    exact (N0 x X).2.2.2

theorem narrowClose {k : Int} (K : 0<k) :
    ∃ p q, le (atom 2) p ∧ e.L p ∧ e.U q ∧ le q (atom 3) ∧ Near k p q ∧
      Close k (constant p) (guess e) ∧ Close k (guess e) (constant q) := by
  obtain ⟨p,q,P,X,Y,Q,N⟩ := EulerNarrowBracket0345.narrow K
  exact ⟨p,q,P,X,Y,Q,N,close K X Y N⟩

#print axioms eventually
#print axioms close
#print axioms narrowClose
end CoefficientPole.EulerBracketReadings0345
