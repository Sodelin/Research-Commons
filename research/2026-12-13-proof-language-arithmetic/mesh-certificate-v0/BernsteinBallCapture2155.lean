import BernsteinPointwiseLocal2150
import OrientedCut
set_option autoImplicit false
namespace CoefficientPole.BernsteinBallCapture2155
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open PoleFixture (In)
open WindowSlope (le)
open MovingWindow (Near)
open RelationalTail (Family Late Sep)
open NamedGraph (constant)
open MetricChart (Close)

private theorem expandRight {k : Int} (K : 0<k) {x y z : Value}
    (S : Sep k x y) (R : le y z) : Sep k x z := by
  unfold RelationalTail.Sep at S ⊢
  unfold le at R
  have H := Int.mul_le_mul_of_nonneg_right S (Int.le_of_lt z.pos)
  have J := Int.mul_le_mul_of_nonneg_left R (Int.le_of_lt (Int.mul_pos K x.pos))
  apply Int.le_of_mul_le_mul_right _ y.pos
  simp only [Int.mul_sub,Int.sub_mul] at H ⊢
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at H J ⊢
  omega

private theorem expandLeft {k : Int} (K : 0<k) {x y z : Value}
    (L : le x y) (S : Sep k y z) : Sep k x z := by
  unfold RelationalTail.Sep at S ⊢
  unfold le at L
  have H := Int.mul_le_mul_of_nonneg_right S (Int.le_of_lt x.pos)
  have J := Int.mul_le_mul_of_nonneg_left L (Int.le_of_lt (Int.mul_pos K z.pos))
  apply Int.le_of_mul_le_mul_right _ y.pos
  simp only [Int.mul_sub,Int.sub_mul] at H ⊢
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at H J ⊢
  omega

theorem captureCell {k : Int} (K : 0<k) {a b : Value} {X : Family}
    (W : ¬Sep k a b) (n : Nat) (inside : ∀ x, Late X n x → In a b x) :
    ∀ t, In a b t → Close k X (constant t) := by
  intro t T
  refine ⟨n,?_⟩
  rintro x y Xn ⟨_,_,rfl⟩
  have I := inside x Xn
  exact ⟨fun S => W (expandRight K (expandLeft K I.1 S) T.2),
    fun S => W (expandRight K (expandLeft K T.1 S) I.2)⟩

theorem localizedSingleton (p : Row) (a b : Value) (O : le a b)
    (X : Family) (H : NamedContinuity.Center a b X) (k : Int) (K : 0<k)
    (n : Nat) (T : ∀ y, Late (BernsteinLocalMargin2140.namedImage p a b X) n y → RationalProgram.Away k y)
    {c : FiniteMarginCover.Cell} {j : Nat}
    (W : ¬ Sep (BernsteinPointwiseLocal2150.radius p a b k) c.1 c.2)
    (contained : ∀ t, In c.1 c.2 t → In a b t)
    (inside : ∀ x, Late X j x → In c.1 c.2 x) :
    FiniteMarginCover.Covers [c] c.1 c.2 ∧
      ∀ d ∈ [c], FiniteMarginCover.Local (read p) d := by
  refine ⟨fun t M => ⟨c,by simp,M⟩,?_⟩
  intro d D
  have E : d = c := List.mem_singleton.mp D
  subst d
  have R := (BernsteinPointwiseLocal2150.signedNeighborhood p a b O X H k K n T).1
  exact BernsteinPointwiseLocal2150.cellMargin p a b O X H k K n T c
    (fun t P => ⟨contained t P,captureCell R W j inside t P⟩)

#print axioms captureCell
#print axioms localizedSingleton
end CoefficientPole.BernsteinBallCapture2155
