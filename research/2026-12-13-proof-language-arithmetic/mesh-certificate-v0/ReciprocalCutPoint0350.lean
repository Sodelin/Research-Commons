import ReciprocalOrder0330
import CutHost
set_option autoImplicit false
namespace CoefficientPole.ReciprocalCutPoint0350
open ModulusZone (Value)
open CutHost (Point rat)
open CutAudit (lt Core)
open WindowSlope (le)
open RationalProgram (inv)
open MovingWindow (atom)
open SignedOrderCore (weak)

def L (X : Point) (p : Value) : Prop := p.v≤0 ∨ 0<p.v ∧ X.U (inv p)
def U (X : Point) (p : Value) : Prop := 0<p.v ∧ X.L (inv p)

theorem strict {p q : Value} (P : 0<p.v) (Q : 0<q.v) (S : lt p q) :
    lt (inv q) (inv p) := by
  apply Int.lt_of_not_ge
  intro H
  exact Int.not_le_of_gt S ((ReciprocalOrder0330.order_iff Q P).mp H)

private theorem signOrder {p q : Value} (P : 0<p.v) (Q : lt p q) : 0<q.v :=
  ReciprocalOrder0330.pointPositive P (weak Q)

private theorem nonpositiveLt {p q : Value} (P : p.v≤0) (Q : 0<q.v) : lt p q := by
  have L0 := Int.mul_nonpos_of_nonpos_of_nonneg P (Int.le_of_lt q.pos)
  exact Int.lt_of_le_of_lt L0 (Int.mul_pos Q p.pos)

theorem core {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (AX : X.L a) (BX : X.U b) : Core (L X) (U X) := by
  constructor
  · intro p L0 U0
    rcases L0 with H|⟨_,H⟩
    · exact Int.not_le_of_gt U0.1 H
    · exact X.core.apart _ U0.2 H
  · intro p q H
    by_cases P : p.v≤0
    · exact .inl (.inl P)
    have PP := Int.lt_of_not_ge P
    have Q := signOrder PP H
    exact (X.core.locate (inv q) (inv p) (strict PP Q H)).elim
      (fun L0 => .inr ⟨Q,L0⟩) (fun U0 => .inl (.inr ⟨PP,U0⟩))
  · intro p P
    rcases P with NP|⟨PP,UP⟩
    · have V := ReciprocalOrder0330.invPositive B
      exact ⟨inv b,nonpositiveLt NP V,.inr ⟨V,by rw [ReciprocalOrder0330.involution B]; exact BX⟩⟩
    obtain ⟨z,Z,U0⟩ := X.core.right (inv p) UP
    have PZ := signOrder A (CutAudit.separated X.core AX U0)
    have V := ReciprocalOrder0330.invPositive PZ
    have R := strict PZ (ReciprocalOrder0330.invPositive PP) Z
    rw [ReciprocalOrder0330.involution PP] at R
    exact ⟨inv z,R,.inr ⟨V,by rw [ReciprocalOrder0330.involution PZ]; exact U0⟩⟩
  · intro p P
    obtain ⟨z,Z,L0⟩ := X.core.left (inv p) P.2
    have PZ := signOrder (ReciprocalOrder0330.invPositive P.1) Z
    have V := ReciprocalOrder0330.invPositive PZ
    have R := strict (ReciprocalOrder0330.invPositive P.1) PZ Z
    rw [ReciprocalOrder0330.involution P.1] at R
    exact ⟨inv z,R,V,by rw [ReciprocalOrder0330.involution PZ]; exact L0⟩

/-- Reciprocal of a positive completed point, certified by rational cut
    tests only. The caller supplies a positive lower cut and upper cut. -/
def point {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (AX : X.L a) (BX : X.U b) : Point :=
  ⟨L X,U X,core A B AX BX,⟨atom 0,.inl (by decide)⟩,
    ⟨inv a,ReciprocalOrder0330.invPositive A,by rw [ReciprocalOrder0330.involution A]; exact AX⟩⟩

theorem lower {X : Point} {a b p : Value} (A : 0<a.v) (B : 0<b.v)
    (AX : X.L a) (BX : X.U b) (P : 0<p.v) :
    (point A B AX BX).L p ↔ X.U (inv p) :=
  ⟨fun H => H.elim (fun L0 => False.elim (Int.not_le_of_gt P L0)) And.right,fun H => .inr ⟨P,H⟩⟩

theorem upper {X : Point} {a b p : Value} (A : 0<a.v) (B : 0<b.v)
    (AX : X.L a) (BX : X.U b) (P : 0<p.v) :
    (point A B AX BX).U p ↔ X.L (inv p) :=
  ⟨And.right,fun H => ⟨P,H⟩⟩

theorem endpoints {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (AX : X.L a) (BX : X.U b) :
    (point A B AX BX).L (inv b) ∧ (point A B AX BX).U (inv a) := by
  constructor
  · exact .inr ⟨ReciprocalOrder0330.invPositive B,by rw [ReciprocalOrder0330.involution B]; exact BX⟩
  · exact ⟨ReciprocalOrder0330.invPositive A,by rw [ReciprocalOrder0330.involution A]; exact AX⟩

theorem involution {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (AX : X.L a) (BX : X.U b) :
    let E := endpoints A B AX BX
    CutHost.Same (point (ReciprocalOrder0330.invPositive B)
      (ReciprocalOrder0330.invPositive A) E.1 E.2) X := by
  have E := endpoints A B AX BX
  have P := ReciprocalOrder0330.invPositive B
  have Q := ReciprocalOrder0330.invPositive A
  dsimp only
  intro p
  by_cases S : 0<p.v
  · have T := ReciprocalOrder0330.invPositive S
    have L0 := (lower P Q E.1 E.2 S).trans (upper A B AX BX T)
    have U0 := (upper P Q E.1 E.2 S).trans (lower A B AX BX T)
    rw [ReciprocalOrder0330.involution S] at L0 U0
    exact ⟨L0,U0⟩
  · have SP : p.v≤0 := Int.le_of_not_gt S
    have AX' := CutAudit.down X.core (weak (nonpositiveLt SP A)) AX
    exact ⟨⟨fun _ => AX',fun _ => .inl SP⟩,
      ⟨fun H => False.elim (S H.1),fun H => False.elim (X.core.apart p AX' H)⟩⟩

#print axioms involution
#print axioms core
#print axioms point
#print axioms lower
#print axioms upper
#print axioms endpoints
end CoefficientPole.ReciprocalCutPoint0350
