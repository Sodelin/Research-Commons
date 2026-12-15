import NamedRootPanel2235
set_option autoImplicit false
namespace CoefficientPole.NamedRootPointPanel2235
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open RelationalTail (Family Upper Lower)
open NamedRootUniquenessInterface2225 (RootAt)
open PolynomialDecisionNamed2200 (NamedRoot)
open NamedContinuity (Center)
open NamedRootPanel2235 (Panel)
open NamedGraph (Agree)

private theorem trans {a b c : Value} (A : le a b) (B : le b c) : le a c :=
  Spike.Stack.transV A B

theorem above_not_upper {X : Family} {q b : Value} (C : Center q b X)
    (U : Upper X q) : False := by
  obtain ⟨r,R,V⟩ := CutShape.upper_round U
  exact RelationalTail.disjoint C.1 (C.2.2.1 r R) V

theorem below_not_lower {X : Family} {a q : Value} (C : Center a q X)
    (L : Lower X q) : False := by
  obtain ⟨r,R,V⟩ := CutShape.lower_round L
  exact RelationalTail.disjoint C.1 V (C.2.2.2 r R)

/-- One nonzero rational seam partitions every named root, without either
    a positive-width middle window or a no-root premise. -/
theorem splitAt (p : Row) (a q b : Value) (AQ : le a q) (QB : le q b)
    (N : (read p q).v≠0) (X : Family) (R : RootAt p a b X) :
    (RootAt p a q X ∧ Upper X q) ∨ (RootAt p q b X ∧ Lower X q) := by
  have AB := trans AQ QB
  rcases NamedRootLocation2230.fromNonzero p AB ⟨AQ,QB⟩ N R.1 R.2 with U|L
  · have C : Center a q X := ⟨R.1.1,R.1.2.1,R.1.2.2.1,
      fun _ H => CutShape.upper_closed (Int.le_of_lt H) U⟩
    exact Or.inl ⟨(NamedRootWindow2230.root_iff p a b a q X
      (fun _ H => ⟨H.1,trans H.2 QB⟩) AB AQ R.1 C).mp R,U⟩
  · have C : Center q b X := ⟨R.1.1,R.1.2.1,fun _ H => CutShape.lower_closed (Int.le_of_lt H) L,
      R.1.2.2.2⟩
    exact Or.inr ⟨(NamedRootWindow2230.root_iff p a b q b X
      (fun _ H => ⟨trans AQ H.1,H.2⟩) AB QB R.1 C).mp R,L⟩

theorem exclusiveAt (p : Row) (a q b : Value) (AQ : le a q) (QB : le q b)
    (N : (read p q).v≠0) (X : Family) (R : RootAt p a b X) :
    (RootAt p a q X ∧ ¬ RootAt p q b X) ∨ (RootAt p q b X ∧ ¬ RootAt p a q X) := by
  rcases splitAt p a q b AQ QB N X R with ⟨WL,U⟩|⟨WR,L⟩
  · exact Or.inl ⟨WL,fun H => above_not_upper H.1 U⟩
  · exact Or.inr ⟨WR,fun H => below_not_lower H.1 L⟩

theorem nonzeroPoint (p : Row) (q : Value) (N : (read p q).v≠0) :
    ¬ NamedRoot p q q := by
  rintro ⟨X,C,R⟩
  have Q : le q q := Int.le_refl _
  exact (NamedRootLocation2230.fromNonzero p Q ⟨Q,Q⟩ N C R).elim
    (above_not_upper C) (below_not_lower C)

/-- Drop-in constructor retaining all existing finite panel reports. -/
def pointSplit {p : Row} {a q b : Value} (AQ : le a q) (QB : le q b)
    (N : (read p q).v≠0) (L : Panel p a q) (R : Panel p q b) : Panel p a b :=
  .split AQ (Int.le_refl _) QB N N (nonzeroPoint p q N) L R

theorem distinctSides (p : Row) (a q b : Value) (AQ : le a q) (QB : le q b)
    (N : (read p q).v≠0) {X Y : Family} (LX : RootAt p a q X) (RY : RootAt p q b Y) :
    ¬ Agree X Y := by
  have Q : le q q := Int.le_refl _
  have U := (NamedRootLocation2230.fromNonzero p AQ ⟨AQ,Q⟩ N LX.1 LX.2).resolve_right
    (below_not_lower LX.1)
  have L := (NamedRootLocation2230.fromNonzero p QB ⟨Q,QB⟩ N RY.1 RY.2).resolve_left
    (above_not_upper RY.1)
  intro A
  exact RelationalTail.disjoint LX.1.1 (RelationalTail.lower_transfer RY.1.1 A.2 L) U

#print axioms splitAt
#print axioms exclusiveAt
#print axioms nonzeroPoint
#print axioms pointSplit
#print axioms distinctSides
end CoefficientPole.NamedRootPointPanel2235
