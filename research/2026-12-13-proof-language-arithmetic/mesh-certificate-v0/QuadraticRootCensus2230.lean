import NamedRootLocation2230
import NamedRootWindow2230
import QuadraticMiddle2230
import QuadraticIrrationalAudit2230
set_option autoImplicit false
namespace CoefficientPole.QuadraticRootCensus2230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedGraph (Agree)
open RelationalTail (Family Upper Lower)
open NamedContinuity (Center)
open MovingWindow (atom)
open WindowSlope (le)
open TwoIrrationalFixture2215 (p l r)
open PoleFixture (In)

private theorem chain {x y z : Value} (A : le x y) (B : le y z) : le x z := by
  have A' := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt z.pos)
  have B' := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt x.pos)
  unfold le at *
  exact Int.le_of_mul_le_mul_right (show (x.v*z.d)*y.d ≤ (z.v*x.d)*y.d from
    Int.le_trans (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using A')
      (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using B')) y.pos

theorem splitRoot (f : Row) (a u v b : Value) (AU : le a u) (UV : le u v) (VB : le v b)
    (U : (MasonGuardRational.read f u).v ≠ 0)
    (V : (MasonGuardRational.read f v).v ≠ 0)
    (No : ¬ PolynomialDecisionNamed2200.NamedRoot f u v)
    (X : Family) (H : RootAt f a b X) : RootAt f a u X ∨ RootAt f v b X := by
  have AB := chain AU (chain UV VB)
  rcases NamedRootLocation2230.fromNonzero f AB ⟨AU,chain UV VB⟩ U H.1 H.2 with L | L
  · have C : Center a u X := ⟨H.1.1,H.1.2.1,H.1.2.2.1,
      fun t T => CutShape.upper_closed (Int.le_of_lt T) L⟩
    exact .inl ((NamedRootWindow2230.root_iff f a b a u X
      (fun _ T => ⟨T.1,chain T.2 (chain UV VB)⟩) AB AU H.1 C).mp H)
  rcases NamedRootLocation2230.fromNonzero f AB ⟨chain AU UV,VB⟩ V H.1 H.2 with R | R
  · have C : Center u v X := ⟨H.1.1,H.1.2.1,
      fun _ T => CutShape.lower_closed (Int.le_of_lt T) L,
      fun _ T => CutShape.upper_closed (Int.le_of_lt T) R⟩
    have E := (NamedRootWindow2230.root_iff f a b u v X
      (fun _ T => ⟨chain AU T.1,chain T.2 VB⟩) AB UV H.1 C).mp H
    exact False.elim (No ⟨X,E.1,E.2⟩)
  · have C : Center v b X := ⟨H.1.1,H.1.2.1,
      fun _ T => CutShape.lower_closed (Int.le_of_lt T) R,H.1.2.2.2⟩
    exact .inr ((NamedRootWindow2230.root_iff f a b v b X
      (fun _ T => ⟨chain (chain AU UV) T.1,T.2⟩) AB VB H.1 C).mp H)

theorem coverage (X : Family) (H : RootAt p (atom 0) (atom 1) X) :
    RootAt p (atom 0) l X ∨ RootAt p r (atom 1) X := by
  refine splitRoot p (atom 0) l r (atom 1) (by decide) (by decide) (by decide)
    (TwoIrrationalFixture2215.noRational l) (TwoIrrationalFixture2215.noRational r) ?_ X H
  exact (PolynomialDecisionNamed2200.exact p l r (by decide)).mpr
    ⟨2,by decide,QuadraticMiddle2230.middle_named⟩

private theorem widenCenter {X : Family} {a b c d : Value} (A : le a c) (B : le d b)
    (H : Center c d X) : Center a b X := by
  refine ⟨H.1,H.2.1,?_,?_⟩
  · intro t T
    apply H.2.2.1
    unfold CutAudit.lt at *
    have U := Int.mul_lt_mul_of_pos_right T c.pos
    have V := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt t.pos)
    apply Int.lt_of_mul_lt_mul_right (a := a.d) _ (Int.le_of_lt a.pos)
    exact Int.lt_of_lt_of_le (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using U)
      (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using V)
  · intro t T
    apply H.2.2.2
    unfold CutAudit.lt at *
    have U := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt t.pos)
    have V := Int.mul_lt_mul_of_pos_right T d.pos
    apply Int.lt_of_mul_lt_mul_right (a := b.d) _ (Int.le_of_lt b.pos)
    exact Int.lt_of_le_of_lt (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using U)
      (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using V)

private theorem distinct {X Y : Family} (A : Center (atom 0) l X) (B : Center r (atom 1) Y) :
    ¬ Agree X Y := by
  intro E
  have U : Upper X TwoIrrationalFixture2215.h := A.2.2.2 _ (by unfold CutAudit.lt; decide)
  have L : Lower Y TwoIrrationalFixture2215.h := B.2.2.1 _ (by unfold CutAudit.lt; decide)
  exact RelationalTail.disjoint A.1 (RelationalTail.lower_transfer B.1 E.2 L) U

theorem exactlyTwo :
    ∃ X Y : Family, RootAt p (atom 0) (atom 1) X ∧ RootAt p (atom 0) (atom 1) Y ∧
      (¬ Agree X Y) ∧
      (∀ Z, RootAt p (atom 0) (atom 1) Z → Agree X Z ∨ Agree Y Z) ∧
      (∀ t : Value, ¬ Agree X (NamedGraph.constant t) ∧ ¬ Agree Y (NamedGraph.constant t)) := by
  obtain ⟨⟨X,HX,UX⟩,⟨Y,HY,UY⟩⟩ := QuadraticIsolatedRoots2225.twoIsolated
  have CX := widenCenter (a:=atom 0) (b:=atom 1) (by decide) (by decide) HX.1
  have CY := widenCenter (a:=atom 0) (b:=atom 1) (by decide) (by decide) HY.1
  have RX := (NamedRootWindow2230.root_iff p (atom 0) (atom 1) (atom 0) l X
      (fun _ T => ⟨T.1,chain T.2 (show le l (atom 1) by decide)⟩)
      (by decide) (by decide) CX HX.1).mpr HX
  have RY := (NamedRootWindow2230.root_iff p (atom 0) (atom 1) r (atom 1) Y
      (fun _ T => ⟨chain (show le (atom 0) r by decide) T.1,T.2⟩)
      (by decide) (by decide) CY HY.1).mpr HY
  exact ⟨X,Y,RX,RY,distinct HX.1 HY.1,
    fun Z R => (coverage Z R).elim (fun L => .inl (UX Z L)) (fun D => .inr (UY Z D)),
    fun t => ⟨QuadraticIrrationalAudit2230.globally_irrational CX RX.2 t,
      QuadraticIrrationalAudit2230.globally_irrational CY RY.2 t⟩⟩

#print axioms exactlyTwo
#print axioms splitRoot
#print axioms coverage
end CoefficientPole.QuadraticRootCensus2230
